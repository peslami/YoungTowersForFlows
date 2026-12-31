module

public import Flows.Anosov.Passages.TransverseAverage

/-! # Existence of transverse measures -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Transverse
open Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace Space M] {A : Flow M} {μ : Measure M} {b : Chart M}

/-- Product in adapted coordinates.
Divide the projected coordinate measure by the finite positive length of the time interval. -/
theorem in_box [IsFiniteMeasure μ] (hb : A.Adapted b)
    (ht : ∀ t, MeasurePreserving (A.act t) μ μ) :
    ∃ m : Measure (ℝ × ℝ), IsFiniteMeasure m ∧ InBox μ b m := by
  obtain ⟨a,d,h,_,_,hh,he⟩ := hb.1
  let I := Ioo (-h) h
  let ρ := coordinateMeasure μ b
  have hρ : IsFiniteMeasure ρ := by unfold ρ coordinateMeasure; infer_instance
  have hp : volume I ≠ 0 := by
    rw [show I = Ioo (-h) h from rfl,Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hf : volume I ≠ ∞ := by
    rw [show I = Ioo (-h) h from rfl,Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  refine ⟨(volume I)⁻¹ • (ρ.map Prod.fst),?_,?_⟩
  · constructor
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hp).lt_top (measure_lt_top _ _)
  intro S hs hm
  have ha := average hm b.open_target.measurableSet (measurableSet_Ioo (a := -h) (b := h))
    (coordinate_target μ b) (translate hb ht he measurableSet_Ioo hs hm)
  rw [← coordinate_read μ hs hm,Measure.prod_smul_left,smul_apply,smul_eq_mul]
  change ρ S = (volume I)⁻¹ * ((ρ.map Prod.fst).prod volume) S
  rw [← ha,← mul_assoc,ENNReal.inv_mul_cancel hp hf,one_mul]

/-- Equilibrium measure in a box.
Apply the invariant measure result to the given equilibrium measure. -/
theorem equilibrium_box {φ : M → ℝ} (he : A.Equilibrium φ μ)
    (hb : A.Adapted b) :
    ∃ m : Measure (ℝ × ℝ), IsFiniteMeasure m ∧ InBox μ b m := by
  let : IsFiniteMeasure μ := ⟨by rw [he.2.1.1]; exact ENNReal.one_lt_top⟩
  exact in_box hb he.2.1.2

end Flows.Anosov.Transverse
