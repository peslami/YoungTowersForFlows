module

public import Flows.Framework.Plaques.OrbitExponent

/-! # Restricting an orbit estimate to part of a unit interval -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
    {f g : M → ℝ} {a b K L C β δ ζ r : ℝ} {p q : M}

omit [MetricSpace M] in
/-- Moving the time window. Translation of
Lebesgue measure moves the starting time into the integrand.
The choice of either endpoint convention gives the same result. -/
theorem unit_window (w : ℝ → ℝ) (a : ℝ) :
    (∫ s in Icc a (a+1), w s) = ∫ s in Ico (0:ℝ) 1, w (s+a) := by
  rw [← setIntegral_congr_set Ico_ae_eq_Icc,← integral_indicator measurableSet_Ico,
    ← integral_indicator measurableSet_Ico,← integral_add_right_eq_self _ a]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    have he : s+a ∈ Ico a (a+1) ↔ s ∈ Ico (0:ℝ) 1 := by
      simp only [mem_Ico]
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    simp only [indicator,he]

variable [BorelSpace M]

/-- Subinterval estimate. Restrict the squared
difference to any subset of the unit window. -/
theorem HolderControl.window (hf : HolderControl f β K) (hb : 0 < β)
    (ψ : BorelFlow M) (p q : M) (a b s : ℝ) {I : Set ℝ} (hi : I ⊆ Icc s (s+1)) :
    (∫ v in I, |f (ψ.act (v+a) p) - f (ψ.act (v+b) q)|^2) ≤
      orbitDifference ψ f (ψ.act s p) (ψ.act s q) a b := by
  have hm (z : M) (t : ℝ) : Measurable fun v => f (ψ.act (v+t) z) :=
    (hf.continuous hb).measurable.comp (ψ.measurable.comp
      ((measurable_id.add measurable_const).prodMk measurable_const))
  have hu : IntegrableOn (fun v => |f (ψ.act (v+a) p) - f (ψ.act (v+b) q)|^2)
      (Icc s (s+1)) := by
    apply (integrableOn_const (C := (K+K)^2) (by simp [Real.volume_Icc])).mono'
      ((continuous_abs.measurable.comp ((hm p a).sub (hm q b))).pow_const _).aestronglyMeasurable
    refine Eventually.of_forall fun v => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (by simpa using hf.bound _) (by simpa using hf.bound _))) _
  refine (setIntegral_mono_set hu (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall hi)).trans_eq ?_
  rw [unit_window,orbitDifference]
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by
    dsimp only
    rw [← ψ.add,← ψ.add,add_right_comm v a,add_right_comm v b]

/-- Backward interval. A negative interval
of length at most one fits a window beginning at time at most
minus one. -/
theorem backward_window {I : Set ℝ} (h : I ⊆ Iio 0) (hi : I ⊆ Icc a (a+1)) :
    ∃ t : ℝ, 1 ≤ t ∧ I ⊆ Icc (-t) (-t+1) := by
  refine ⟨max 1 (-a),le_max_left _ _,fun v hv => ?_⟩
  have he : v < 0 := h hv
  obtain ⟨hl,hr⟩ := hi hv
  rw [mem_Icc]
  rcases le_total 1 (-a) with ht | ht
  · rw [max_eq_right ht]; constructor <;> linarith
  · rw [max_eq_left ht]; constructor <;> linarith

end Flows.Framework
