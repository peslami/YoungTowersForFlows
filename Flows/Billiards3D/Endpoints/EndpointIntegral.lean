import Flows.Billiards3D.Endpoints.Products
import Flows.Billiards3D.Endpoints.Clean

/-! # The integral estimates on the periodic section at the chosen offset -/

open Set Billiard3D Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table}

/-- Realized measurable. -/
theorem realized_measurable (hT : T.FiniteHorizon) : MeasurableSet (realized T) := by
  have he : realized T = clearBoth T := Set.ext fun x => (clear_iff hT x).symm
  rw [he]
  exact clear_meas hT

/-- Slice borel. -/
theorem slice_borel (hT : T.FiniteHorizon) (z : Orbit T) (n : ℕ) :
    MeasurableSet (slice z 0 n) := slice_measurable (realized_measurable hT) z n

/-- One-sided bounds on the lifted section.
Both directions use the same constant for every length. -/
theorem section_integrals (hT : T.FiniteHorizon) (d : Control T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫⁻ x, ENNReal.ofReal (sectionProduct T n x) ∂T.muFlat (offset T)) ≤ ENNReal.ofReal (C^n) ∧
      (∫⁻ x, ENNReal.ofReal (sectionReverse T n x) ∂T.muFlat (offset T)) ≤ ENNReal.ofReal (C^n) :=
  section_integrals_of_realized hT d (realized_measurable hT) (ae_orbit hT)

/-- Endpoints, the symmetric product.
The orbit formula is sectionBoth_eq. The empty product contributes one. -/
theorem section_integral_both (hT : T.FiniteHorizon) (d : Control T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫⁻ x, ENNReal.ofReal (sectionBoth T n x) ∂T.muFlat (offset T)) ≤ ENNReal.ofReal (C^n) := by
  obtain ⟨C,hC,h⟩ := section_integrals hT d
  exact ⟨C,hC,fun n => both_bound (h n).1 (h n).2⟩

end Flows.Billiards3D.Section.Curvature
