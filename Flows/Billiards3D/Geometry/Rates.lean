import Flows.Billiards3D.Geometry.Incidence
import Flows.Billiards3D.Geometry.Alignment

/-! # A common rate for distances and time differences -/

open Billiard3D
namespace Flows.Billiards3D.Section

/-- For Lemma 19.3. Choose a common collision rate before the incidence
factor. The same alignment constant works for both time directions and
every allowed exponent. -/
theorem alignment_rates {T : Table} (hT : T.FiniteHorizon) :
    ∃ C lam, PairRates T C lam ∧ ∀ d > (0:ℝ), ∃ B, ∀ β, 0 < β → β ≤ lam →
      Alignment T lam β d B := by
  obtain ⟨C,lam,h⟩ := pair_rates hT
  refine ⟨C,lam,h,fun d hd => ?_⟩
  obtain ⟨B,hB⟩ := h.alignment hd
  exact ⟨B,fun β _ => hB β⟩

end Flows.Billiards3D.Section
