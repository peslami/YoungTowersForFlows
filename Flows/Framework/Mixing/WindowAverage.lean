module

public import Flows.Framework.Mixing.ThickProfile

/-! # Removing the height average -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
universe v
variable [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} {σ : SignedMeasure M} {C A a c δ : ℝ}
variable {μ : Measure M} {P d q t : ℝ} {g : M → ℝ}
namespace Thickening
variable {ξ γ N : ℝ} {k : ℝ → ℝ} {F : X → ℝ}

/-- Observation averaged in time. The
starting phase is fixed during the height integration. -/
noncomputable def average (ψ : BorelFlow M) (k : ℝ → ℝ) (g : M → ℝ)
    (t : ℝ) (p : M) := ∫ s, k s * g (ψ.act (t+s) p)

variable [BorelSpace M]

/-- Cost of thickening. Only the Lipschitz
bound in elapsed time is used for the difference. -/
theorem Kernel.approx (h : Kernel k δ ξ K) (hg : FlowTest ψ L g)
    (t : ℝ) (p : M) :
    |g (ψ.act t p) - average ψ k g t p| ≤ L * δ := by
  let f (s : ℝ) := k s * g (ψ.act (t+s) p)
  have hf : Measurable f := h.measurable.mul (hg.measurable.comp
    (ψ.measurable.comp ((measurable_const.add measurable_id).prodMk measurable_const)))
  have hi : Integrable f := h.integral.mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs]
      unfold f
      rw [abs_mul,abs_of_nonneg (h.nonneg s)]
      exact mul_le_of_le_one_right (h.nonneg _) (hg.bound _))
  have he : g (ψ.act t p) = ∫ s, k s * g (ψ.act t p) := by
    rw [integral_mul_const,h.mass,one_mul]
  change |g (ψ.act t p) - ∫ s, f s| ≤ _
  rw [he,← integral_sub (h.integral.mul_const _) hi,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono ((h.integral.mul_const _).sub hi).norm
      (h.integral.mul_const (L*δ)) ?_).trans_eq ?_)
  · intro s
    simp only [Pi.sub_apply,Real.norm_eq_abs,f,← mul_sub,abs_mul,abs_of_nonneg (h.nonneg s)]
    rcases le_or_gt |s| δ with hs | hs
    · apply mul_le_mul_of_nonneg_left _ (h.nonneg s)
      rw [add_comm t s,ψ.add,abs_sub_comm]
      exact (hg.time _ _).trans (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hg.constant))
    · simp [h.support s hs]
  · rw [integral_mul_const,h.mass,one_mul]

/-- Borel average. Measurability is retained
after integration over the height. -/
theorem Kernel.measurable_average (h : Kernel k δ ξ K) (hg : FlowTest ψ L g) (t : ℝ) :
    Measurable (average ψ k g t) := by
  have hm : Measurable fun p : M × ℝ => k p.2 * g (ψ.act (t+p.2) p.1) :=
    (h.measurable.comp measurable_snd).mul (hg.measurable.comp
      (ψ.measurable.comp ((measurable_const.add measurable_snd).prodMk measurable_fst)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

omit [MetricSpace X] in
/-- Weighted averaging error. The same height
estimate applies at each future of the chosen plaque. -/
theorem Kernel.weighted (h : Kernel k δ ξ K) (hg : FlowTest ψ L g)
    {ν : Measure X} (hν : ν univ = 1) (hm : Measurable F) (hf : ∀ x, |F x| ≤ N)
    {o : X → M} (ho : Measurable o) (t : ℝ) :
    |(∫ x, F x * g (ψ.act t (o x)) ∂ν) -
      ∫ x, F x * average ψ k g t (o x) ∂ν| ≤ N * (L*δ) := by
  let _ : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.one_lt_top⟩
  let f := fun x => F x * g (ψ.act t (o x))
  let a := fun x => F x * average ψ k g t (o x)
  have hm₁ : Measurable f := hm.mul (hg.measurable.comp ((ψ.time t).comp ho))
  have hm₂ : Measurable a := hm.mul ((h.measurable_average hg t).comp ho)
  have hi : Integrable f ν := (integrable_const N).mono' hm₁.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      unfold f
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hg.bound _)).trans (hf x))
  have hb (x) : ‖(f-a) x‖ ≤ N * (L*δ) := by
    simp only [Pi.sub_apply,f,a,Real.norm_eq_abs,← mul_sub,abs_mul]
    exact mul_le_mul (hf x) (h.approx hg _ _) (abs_nonneg _) ((abs_nonneg _).trans (hf x))
  have hd : Integrable (f-a) ν := (integrable_const _).mono'
    (hm₁.sub hm₂).aestronglyMeasurable (Eventually.of_forall hb)
  have ha : Integrable a ν := by simpa using hi.sub hd
  change |(∫ x, f x ∂ν) - ∫ x, a x ∂ν| ≤ _
  rw [← integral_sub hi ha,← Real.norm_eq_abs]
  simpa [Measure.real,hν] using
    (norm_integral_le_of_norm_le_const (μ := ν) (f := f-a) (Eventually.of_forall hb))

end Thickening
end Flows.Framework
