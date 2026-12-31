module

public import Flows.Anosov.RelativeMotion.RelativeDirectionStep

/-! # Local choice of the comparison exponent -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U : Box A} {x y z e : ℝ × ℝ} {B η : ℝ}

local notation "Pairs" => (ℝ × ℝ) × (ℝ × ℝ)

/-- Separated labels.
Use the positive distance to control small exponents off the diagonal. -/
theorem separated (hU : U ∈ s) (hne : x ≠ y)
    (hB : 0 ≤ B) (hb : ∀ z ∈ full U, |A.pull U.b z e| ≤ B) :
    ∀ᶠ p : ℝ × Pairs in (𝓝[>] 0) ×ˢ 𝓝 (x,y), p.2.1 ∈ full U → p.2.2 ∈ full U →
      DirectionStep s U e (4*B) p.1 p.2.1 p.2.2 := by
  have ht : Tendsto (fun p : ℝ × Pairs => ‖p.2.1-p.2.2‖^p.1)
      ((𝓝[>] 0) ×ˢ 𝓝 (x,y)) (𝓝 1) := by
    have hh : ContinuousAt (fun p : ℝ × Pairs => ‖p.2.1-p.2.2‖^p.1) (0,x,y) :=
      (continuousAt_snd.fst.sub continuousAt_snd.snd).norm.rpow continuousAt_fst
        (.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
    have he := hh.tendsto
    rw [Real.rpow_zero,nhds_prod_eq] at he
    exact he.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
  filter_upwards [ht.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    tendsto_fst self_mem_nhdsWithin] with p hp ha hx hy
  have hα := (show (1:ℝ)/2 ≤ ‖p.2.1-p.2.2‖^p.1 from hp)
  refine ⟨U,hU,p.2.1,hx,p.2.1,hx,?_,?_⟩
  · have ha : 0 < p.1 := ha
    rw [sub_self,norm_zero,Real.zero_rpow ha.ne']
    linarith
  rw [sub_self,abs_zero,mul_zero,add_zero]
  exact (abs_sub _ _).trans ((add_le_add (hb _ hx) (hb _ hy)).trans
    (by nlinarith [mul_le_mul_of_nonneg_left hα hB]))

/-- Close labels.
Choose all sufficiently small positive exponents for a fixed flight. -/
theorem close_directions (hc : ∀ p : M, ∃ V ∈ s, p ∈ V.core)
    (hd : ∀ V ∈ s, ∀ p ∈ V.outerBox, DiskAt A η V.b p) (hη : 0 < η) (hη' : η ≤ 1)
    (hU : U ∈ s) (hz : z ∈ full U) (he : Direction e)
    (hB : 0 ≤ B) (hb : ∀ V ∈ s, ∀ z ∈ full V, |A.pull V.b z e| ≤ B) :
    ∃ C : ℝ, ∀ᶠ p : ℝ × Pairs in (𝓝[>] 0) ×ˢ 𝓝 (z,z),
      DirectionStep s U e C p.1 p.2.1 p.2.2 := by
  have hx := U.outer (full_outer hz)
  obtain ⟨T,V,hV,hq,hc'⟩ := contracted_flight hc hx he
  have hf := regular_flight U.adapted (U.b.map_target hx)
    (hd U hU _ (full_disk hz)).regular
    (hd V hV _ (V.inner_outer (V.core_inner hq))).regular hη.le hη'
  rw [U.b.right_inv hx] at hf
  obtain ⟨K,L,hL,h⟩ := flight_pairs hz he hq hc' hf hB (hb _ hV)
  have hl : ∀ᶠ α in 𝓝[>] (0:ℝ), L^α ≤ 2 := by
    have hl : ContinuousAt (fun α => L^α) (0:ℝ) :=
      continuousAt_const.rpow continuousAt_id (.inl hL.ne')
    exact (hl.eventually (ge_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  refine ⟨max K 0,?_⟩
  filter_upwards [tendsto_snd.eventually h,tendsto_snd.eventually (HolderDerivative.short_pairs z),
    tendsto_fst.eventually hl,tendsto_fst self_mem_nhdsWithin,
    tendsto_fst (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hη))] with p hp ht hL' ha ha'
  have ha : 0 < p.1 := ha
  obtain ⟨u,hu,v,hv,hl,hv'⟩ := hp
  refine ⟨V,hV,u,hu,v,hv,?_,hv'.trans (add_le_add_left ?_ _)⟩
  · refine (Real.rpow_le_rpow (norm_nonneg _) hl ha.le).trans ?_
    rw [Real.mul_rpow hL.le (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right hL' (by positivity)
  exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge'
    (norm_nonneg _) ht ha.le ha') (by positivity) (le_max_right _ _)

end Flows.Anosov.Relative
