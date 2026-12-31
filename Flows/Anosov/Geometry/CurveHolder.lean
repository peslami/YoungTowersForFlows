module

public import Flows.Anosov.Geometry.ChartNeighborhood

/-! # Local Hölder regularity of first derivatives -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Charts
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {η C : ℝ} {U : Set E} {f : E → F} {g : F → G} {x : E}

/-- Local Hölder derivative.
Require a common estimate for every pair of points in a neighborhood. -/
def HolderDerivative (η : ℝ) (f : E → F) (x : E) : Prop :=
  ContDiffAt ℝ 1 f x ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : E × E in 𝓝 (x,x),
    ‖fderiv ℝ f p.1-fderiv ℝ f p.2‖ ≤ C * ‖p.1-p.2‖^η


omit [NormedSpace ℝ E] in
/-- Nearby pairs.
Restrict both arguments so that their distance is at most one. -/
theorem HolderDerivative.short_pairs (x : E) :
    ∀ᶠ p : E × E in 𝓝 (x,x), ‖p.1-p.2‖ ≤ 1 := by
  have h : ContinuousAt (fun p : E × E => ‖p.1-p.2‖) (x,x) :=
    (continuousAt_fst.sub continuousAt_snd).norm
  exact h.eventually (ge_mem_nhds (by simp))

/-- Local regularity from open set estimates.
Use the derivative bound on nearby pairs to obtain continuity of the derivative. -/
theorem HolderDerivative.of_open (he : 0 < η) (hC : 0 ≤ C) (ho : IsOpen U) (hx : x ∈ U)
    (hf : ∀ y ∈ U, DifferentiableAt ℝ f y ∧ ∀ z ∈ U, ‖z-y‖ ≤ 1 →
      ‖fderiv ℝ f z-fderiv ℝ f y‖ ≤ C * ‖z-y‖^η) :
    HolderDerivative η f x := by
  constructor
  · have hd : ContDiffOn ℝ 1 f U := by
      rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen ho]
      refine ⟨fun y hy => (hf y hy).1.differentiableWithinAt,by simp,
        contDiffOn_zero.mpr ?_⟩
      intro y hy
      apply ContinuousAt.continuousWithinAt
      rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
      have h₀ : Tendsto (fun z => ‖z-y‖) (𝓝 y) (𝓝 0) := by
        simpa using (tendsto_id (α := E) (x := 𝓝 y) |>.sub (tendsto_const_nhds (x := y))).norm
      have h₁ : Tendsto (fun z => C * ‖z-y‖^η) (𝓝 y) (𝓝 0) := by
        simpa using (h₀.rpow_const_nhds_zero he).const_mul C
      refine squeeze_zero' (.of_forall fun z => norm_nonneg _) ?_ h₁
      filter_upwards [ho.mem_nhds hy,h₀.eventually (ge_mem_nhds zero_lt_one)] with z hz hr
      exact (hf y hy).2 z hz hr
    exact hd.contDiffAt (ho.mem_nhds hx)
  · refine ⟨C,hC,?_⟩
    filter_upwards [continuousAt_fst (ho.mem_nhds hx),continuousAt_snd (ho.mem_nhds hx),
      HolderDerivative.short_pairs x] with p hp hq hr
    exact (hf _ hq).2 _ hp hr

/-- Twice differentiable data.
A locally Lipschitz derivative gives every exponent between zero and one. -/
theorem HolderDerivative.of_two (he : 0 ≤ η) (he' : η ≤ 1) (hf : ContDiffAt ℝ 2 f x) :
    HolderDerivative η f x := by
  obtain ⟨K,V,hV,h⟩ := bounded_lipschitz (hf.fderiv_right
    (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2))
  have hK := (norm_nonneg _).trans (h x (mem_of_mem_nhds hV)).1
  refine ⟨hf.of_le (by norm_num),K,hK,?_⟩
  filter_upwards [continuousAt_fst hV,continuousAt_snd hV,HolderDerivative.short_pairs x] with p hp hq hr
  apply ((h _ hp).2 _ hq).trans
  apply mul_le_mul_of_nonneg_left _ hK
  simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hr he he'

/-- Bounded derivative near a point.
Use continuity to bound the operator norm. -/
theorem HolderDerivative.local_bound (hf : HolderDerivative η f x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ ‖fderiv ℝ f y‖ ≤ K := by
  refine ⟨‖fderiv ℝ f x‖+1,by positivity,?_⟩
  filter_upwards [hf.1.eventually (by simp),(hf.1.continuousAt_fderiv one_ne_zero).norm.eventually
    (ge_mem_nhds (show ‖fderiv ℝ f x‖ < ‖fderiv ℝ f x‖ + 1 by linarith))] with y hy hy'
  exact ⟨hy.differentiableAt one_ne_zero,hy'⟩

/-- Local Lipschitz estimate.
Estimate the change in function values at two nearby points. -/
theorem HolderDerivative.pair (hf : HolderDerivative η f x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z : E × E in 𝓝 (x,x), ‖f z.1-f z.2‖ ≤ K * ‖z.1-z.2‖ := by
  obtain ⟨K,V,hV,h⟩ := bounded_lipschitz hf.1
  refine ⟨K,(norm_nonneg _).trans (h _ (mem_of_mem_nhds hV)).1,?_⟩
  filter_upwards [continuousAt_fst hV,continuousAt_snd hV] with p hp hq
  exact (h _ hp).2 _ hq

/-- Composition of regular maps.
In the chain rule vary the two linear factors successively. -/
theorem HolderDerivative.comp (hg : HolderDerivative η g (f x)) (hf : HolderDerivative η f x)
    (he : 0 ≤ η) : HolderDerivative η (g ∘ f) x := by
  obtain ⟨M,hM,hm⟩ := hf.local_bound
  obtain ⟨N,hN,hn⟩ := hg.local_bound
  obtain ⟨K,hK,hk⟩ := hf.pair
  obtain ⟨A,hA,ha⟩ := hf.2
  obtain ⟨B,hB,hb⟩ := hg.2
  have h : ContinuousAt (fun z : E × E => (f z.1,f z.2)) (x,x) :=
    (hf.1.continuousAt.comp continuousAt_fst).prodMk (hf.1.continuousAt.comp continuousAt_snd)
  have hp := hf.1.continuousAt.eventually hn
  refine ⟨hg.1.comp x hf.1,N*A + B*K^η*M,by positivity,?_⟩
  filter_upwards [continuousAt_fst hm,continuousAt_snd hm,continuousAt_fst hp,
    continuousAt_snd hp,hk,ha,h.eventually hb] with p h₁ h₂ h₃ h₄ h₅ h₆ h₇
  let L := fun y => fderiv ℝ g (f y)
  let D := fderiv ℝ f
  have h₈ : ‖L p.1-L p.2‖ ≤ B*K^η * ‖p.1-p.2‖^η := by
    rw [mul_assoc,← Real.mul_rpow hK (norm_nonneg _)]
    exact h₇.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (norm_nonneg _) h₅ he) hB)
  rw [fderiv_comp _ h₃.1 h₁.1,fderiv_comp _ h₄.1 h₂.1]
  calc
    _ = ‖(L p.1).comp (D p.1-D p.2) + (L p.1-L p.2).comp (D p.2)‖ := by
      congr 1
      ext v
      simp only [L,D,ContinuousLinearMap.comp_apply,sub_apply,add_apply,map_sub]
      abel
    _ ≤ N*(A*‖p.1-p.2‖^η) + B*K^η*‖p.1-p.2‖^η*M :=
      (norm_add_le _ _).trans (add_le_add
        (((L p.1).opNorm_comp_le _).trans (mul_le_mul h₃.2 h₆ (norm_nonneg _) hN))
        (((L p.1-L p.2).opNorm_comp_le _).trans (mul_le_mul h₈ h₂.2
          (norm_nonneg _) (by positivity))))
    _ = _ := by ring

end Flows.Anosov.Charts
