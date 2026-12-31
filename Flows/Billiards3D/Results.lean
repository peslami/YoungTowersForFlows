import Flows.Billiards3D.CollisionMixing
import Flows.Billiards3D.Mixing.ContactTower
import Flows.Billiards3D.Rotation.SingleFront

/-! # Volume mixing and equidistribution of individual fronts

Both results use qualitative collision mixing derived from finite horizon.
The conditional estimates in the two application modules can be used
separately from the proof of that qualitative limit. -/

open Billiard3D Flows.Framework Flows.Billiards3D.Motion
noncomputable section
namespace Flows.Billiards3D
variable {T : Table}

namespace Section

/-- Theorem C (Normalized Liouville volume). -/
theorem volume_mixing (hT : T.FiniteHorizon)
    (a b : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ CorrelationRate (flow hT) (vol hT) ℝ a b P d ∧
      CorrelationRate (flow hT) (vol hT) ℂ a b (4*P) d :=
  volume_mixing_of_collision_mixing hT (mixing_of_finiteHorizon hT) a b ha ha' hb hb'

end Section

namespace Front

/-- Theorem D (Single wave fronts and heirs). -/
theorem theoremD (hT : T.FiniteHorizon) :
    (∀ γ : ℝ, 0 < γ → γ < 1/2 → ∃ h : ℝ, ∃ P : Params, P.γ = γ ∧ FrontClass T P h) ∧
    ∀ (P : Params) (h : ℝ), FrontClass T P h → ∀ K : ℝ,
      ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ α : ℝ, 0 < α → α ≤ 1 →
        FrontRate hT P ℝ K α B (α*c/2) ∧ FrontRate hT P ℂ K α (4*B) (α*c/2) :=
  front_rates_of_collision_mixing hT (mixing_of_finiteHorizon hT)

end Front

end Flows.Billiards3D
end
