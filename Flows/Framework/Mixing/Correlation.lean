module

public import ErgodicTheory.Observables.Bounds
public import Flows.Framework.Plaques.HolderEnvelope

/-! # Correlations of bounded test functions -/

@[expose] public section
open MeasureTheory Set Filter Function Topology
namespace Flows.Framework
variable {M E : Type*} [MetricSpace M] [NormedAddCommGroup E]
    {α β δ K L P d t : ℝ}
variable [MeasurableSpace M] {ψ : BorelFlow M} {μ : Measure M}
    {𝕜 : Type*} [RCLike 𝕜]

variable [BorelSpace M] {f g : M → 𝕜}

/-- Integrable observable. The phase measure is
finite and the bound applies everywhere. -/
theorem HolderControl.integrable [IsFiniteMeasure μ] (h : HolderControl f α K)
    (ha : 0 < α) : Integrable f μ :=
  (integrable_const K).mono' (h.continuous ha).measurable.aestronglyMeasurable
    (Eventually.of_forall h.bound)

/-- Integrable product. The phase measure need
not be invariant for this assertion. -/
theorem HolderControl.product [IsFiniteMeasure μ] (hf : HolderControl f α K)
    (hg : HolderControl g β L) (ha : 0 < α) (hb : 0 < β) (ψ : BorelFlow M) (t : ℝ) :
    Integrable (fun x => f x * g (ψ.act t x)) μ := by
  have hm : Measurable (fun x => f x * g (ψ.act t x)) :=
    (hf.continuous ha).measurable.mul ((hg.continuous hb).measurable.comp (ψ.time t))
  apply (integrable_const (K*L)).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [norm_mul]
    exact mul_le_mul (hf.bound x) (hg.bound _) (norm_nonneg _) hf.nonneg

omit [BorelSpace M] [MetricSpace M] in
/-- Bounded integral. Normalization retains the
pointwise upper bound. -/
theorem mean_bound [NormedSpace ℝ E] (hm : μ univ = 1) {u : M → E} (hu : ∀ x, ‖u x‖ ≤ K) :
    ‖∫ x, u x ∂μ‖ ≤ K := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  simpa [Measure.real,hm] using norm_integral_le_of_norm_le_const (μ := μ)
    (f := u) (Eventually.of_forall hu)

/-- Cost of approximating the second test.
Uniform approximation controls both terms of the correlation. -/
theorem correlation_error (ψ : BorelFlow M) (hm : μ univ = 1)
    (hf : HolderControl f α K) (hg : HolderControl g β L) (ha : 0 < α) (hb : 0 < β)
    {u : M → 𝕜} (hu : HolderControl u 1 P) (he : ∀ x, ‖g x - u x‖ ≤ δ) (t : ℝ) :
    ‖correlation ψ μ f g t - correlation ψ μ f u t‖ ≤ 2*K*δ := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  rw [correlation,correlation,sub_sub_sub_comm,← mul_sub,
    ← integral_sub (hf.product hg ha hb ψ t) (hf.product hu ha one_pos ψ t),
    ← integral_sub (hg.integrable hb) (hu.integrable one_pos)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,two_mul,add_mul]
  refine add_le_add (mean_bound hm fun x => ?_) (mul_le_mul (mean_bound hm hf.bound)
    (mean_bound hm he) (norm_nonneg _) hf.nonneg)
  rw [← mul_sub,norm_mul]
  exact mul_le_mul (hf.bound _) (he _) (norm_nonneg _) hf.nonneg

end Flows.Framework
