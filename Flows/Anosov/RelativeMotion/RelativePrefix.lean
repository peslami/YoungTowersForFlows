module

public import Flows.Anosov.RelativeMotion.RelativeJoint

/-! # Averages of fixed initial blocks -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {P : Parameters A} {x y l : ℝ} {T : Chain A} {J : Set ℝ} {w : ℝ → ℝ}

/-- Continuity near the reference point.
Combine both orientations of the stopped intervals. -/
theorem Stops.near (h : Stops P U T x J l) (hw : ContinuousOn w J) (hy : y ∈ J)
    (hj : IsCompact J) (m : ℕ) :
    ∃ a > 0, ContinuousOn (T.block w y m) (Icc (x-a) (x+a) ×ˢ J) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp (h m)
  let a := δ / 2
  have ha : 0 < a := half_pos hδ
  have ht (v : ℝ) (hv : |v| = a) :
      ContinuousOn (T.block w y m) (uIcc x (x+v) ×ˢ J) := by
    have hp : v ∈ ball (0:ℝ) δ := by
      rw [mem_ball,Real.dist_eq,sub_zero,hv]
      exact half_lt_self hδ
    have hn : v ≠ 0 := abs_pos.mp (hv.symm ▸ ha)
    obtain ⟨n,hm,R,hS,hi,hj',_⟩ := @hd v ⟨hp,hn⟩
    rw [← hi,← hj']
    exact block_joint (P := P) hS hm.le (by rwa [hj']) (by rwa [hj'])
  have h₁ := ht (-a) (by rw [abs_neg,abs_of_pos ha])
  have h₂ := ht a (abs_of_pos ha)
  rw [← sub_eq_add_neg,uIcc_of_ge (by linarith)] at h₁
  rw [uIcc_of_le (by linarith)] at h₂
  refine ⟨a,ha,(h₁.union_of_isClosed h₂
    (isClosed_Icc.prod hj.isClosed) (isClosed_Icc.prod hj.isClosed)).mono ?_⟩
  rintro ⟨u,z⟩ ⟨⟨hu,hv⟩,hz⟩
  rcases le_total u x with h'|h'
  · exact Or.inl ⟨⟨hu,h'⟩,hz⟩
  exact Or.inr ⟨⟨h',hv⟩,hz⟩

/-- Uniform convergence of initial averages.
Use compactness of the stable label interval. -/
theorem prefix_average {f : ℝ × ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hj : IsCompact J) (hc : ContinuousOn f (Icc (x-a) (x+a) ×ˢ J)) :
    TendstoUniformlyOn (fun h z => (∫ u in x..x+h, f (u,z)) / h)
      (fun z => f (x,z)) (𝓝[≠] 0) J := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hj).uniformContinuousOn_of_continuous hc) _ (half_pos hε)
  have hx : x ∈ Icc (x-a) (x+a) := ⟨by linarith,by linarith⟩
  have ht : ∀ᶠ h in 𝓝[≠] (0:ℝ), |h| < min a δ := by
    have h₀ : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact h₀.abs.eventually (gt_mem_nhds (by simpa using lt_min ha hδ))
  filter_upwards [ht,self_mem_nhdsWithin] with h hh hn
  have hn : h ≠ 0 := hn
  have hi : uIcc x (x+h) ⊆ Icc (x-a) (x+a) := by
    obtain ⟨hu,hv⟩ := abs_lt.mp (lt_min_iff.mp hh).1
    exact ordConnected_Icc.uIcc_subset hx ⟨by linarith,by linarith⟩
  intro z hz
  have hs : ContinuousOn (fun u => f (u,z)) (uIcc x (x+h)) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const)
      (show MapsTo (fun u => (u,z)) _ _ from fun _ hu => ⟨hi hu,hz⟩)
  have hm : |(∫ u in x..x+h, f (u,z)) - h*f (x,z)| ≤ ε/2 * |h| := by
    have he : (∫ _ in x..x+h, f (x,z)) = h*f (x,z) := by
      rw [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul]
    rw [← he,← intervalIntegral.integral_sub hs.intervalIntegrable intervalIntegrable_const,
      ← Real.norm_eq_abs]
    have he' := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u => f (u,z)-f (x,z)) (a := x) (b := x+h) (C := ε/2)
    rw [add_sub_cancel_left] at he'
    apply he'
    intro u hu
    have h' := uIoc_subset_uIcc hu
    rw [← dist_eq_norm]
    apply le_of_lt (hd (u,z) ⟨hi h',hz⟩ (x,z) ⟨hx,hz⟩ ?_)
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq]
    exact (abs_sub_left_of_mem_uIcc h').trans_lt
      (by rw [add_sub_cancel_left]; exact (lt_min_iff.mp hh).2)
  rw [dist_comm,Real.dist_eq,div_sub' hn,abs_div]
  exact ((div_le_iff₀ (abs_pos.mpr hn)).mpr hm).trans_lt (half_lt_self hε)

end Flows.Anosov.Relative
