import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # The second future coordinate at a fixed first coordinate -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {R : Set (X × X)}

/-- Restriction to the allowed increments.
At a point of the first projection, normalize the restriction to the
corresponding fiber. The value on a null fiber is the zero measure. -/
def target (μ : Measure X) (R : Set (X × X)) (x : X) :=
  (μ (Prod.mk x ⁻¹' R))⁻¹ • μ.restrict (Prod.mk x ⁻¹' R)

/-- Measurability in the starting coordinate. -/
theorem target_meas [IsFiniteMeasure μ] (hr : MeasurableSet R) :
    Measurable (target μ R) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he : MeasurableSet (Prod.snd ⁻¹' s ∩ R) := (measurable_snd hs).inter hr
  simp_rw [target, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  exact (measurable_measure_prodMk_left (ν:=μ) hr).inv.mul
    (measurable_measure_prodMk_left (ν:=μ) he)

/-- Mass on a positive fiber. -/
theorem target_mass [IsFiniteMeasure μ] {x : X} (hx : 0 < μ (Prod.mk x ⁻¹' R)) :
    target μ R x univ = 1 := by
  rw [target,smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hx.ne' (measure_ne_top _ _)

/-- Support on the allowed increments. -/
theorem target_mem (hr : MeasurableSet R) (x : X) : ∀ᵐ u ∂target μ R x, (x,u) ∈ R :=
  Measure.ae_smul_measure (ae_restrict_mem (measurable_prodMk_left hr)) _

end Flows.Billiards3D.Section
