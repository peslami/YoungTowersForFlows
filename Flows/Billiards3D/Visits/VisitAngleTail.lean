import Flows.Billiards3D.Visits.VisitRepresentative

/-! # VisitAngleTail -/

open Billiard3D MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {f : E3 × E3 → ℝ} {C : ℝ} {m : ℕ}

/-- For a fixed flight count the exponential integral
bound controls all regular representatives simultaneously. -/
theorem angle_tail (hT : T.FiniteHorizon) (hc : 0 < C) (hf : Measurable f)
    (g : Orbit T → ℝ) (hg : ∀ w : Orbit T, f (w.atSection 0) = g w)
    (hv : ∀ (w : Orbit T) (v : Fin 3 → ℤ), g (w.translate v) = g w)
    (hi : (∫⁻ x, ENNReal.ofReal (f x) ∂T.muFlat (offset T)) ≤ ENNReal.ofReal (C^m)) :
    ∃ E : Set (Phase T), MeasurableSet E ∧
      flat (periodic hT) E ≤ ENNReal.ofReal (exp (-(m:ℝ))) ∧
      ∀ w : Orbit T, w.point (periodic hT) 0 ∉ E → g w ≤ (C * exp 1)^m := by
  let a := (C * exp 1)^m
  have ha : 0 < a := by unfold a; positivity
  let F := fun p : Phase T => ENNReal.ofReal (f (lift p))
  have hm : Measurable F := (hf.comp (lift_meas T)).ennreal_ofReal
  refine ⟨{p | ENNReal.ofReal a ≤ F p},measurableSet_le measurable_const hm,?_,?_⟩
  · apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha).ne'
      ENNReal.ofReal_ne_top).mp
    refine (mul_meas_ge_le_lintegral hm _).trans ?_
    unfold F
    rw [section_integral hT hf (fun w v => by rw [hg,hg,hv]),← ENNReal.ofReal_mul ha.le]
    unfold a
    rw [mul_pow,mul_assoc,← exp_nat_mul,← exp_add,mul_one,add_neg_cancel,exp_zero,mul_one]
    exact hi
  intro w hw
  obtain ⟨v,he⟩ := representative hT w
  have hx : F (w.point (periodic hT) 0) ≤ ENNReal.ofReal a := le_of_not_ge hw
  unfold F at hx
  rw [he,hg,hv] at hx
  exact (ENNReal.ofReal_le_ofReal_iff ha.le).mp hx

end Flows.Billiards3D.Section
