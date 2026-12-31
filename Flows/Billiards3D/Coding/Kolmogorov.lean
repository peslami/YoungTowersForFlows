import Flows.Ergodic.Mixing
import Flows.Billiards3D.Coding.Pinsker

/-! # The generating one-sided algebra of the collision shift -/
open Set Billiard3D MeasureTheory Filter FlowEntropy
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Coding
open Curvature Patch
variable {T : Table}
local notation "X" => E3 × E3

/-- The nonnegative symbols form a K-algebra in the invertible collision model. -/
theorem collision_K (hT : T.FiniteHorizon) :
    KCriterion (alg origin ⊔ future (shift (Alphabet T)) origin) (mass hT) (shift (Alphabet T)) := by
  let _ := finite hT
  let _ := Fintype.ofFinite (Alphabet T)
  have he : MeasurePreserving (shift (Alphabet T)) (mass hT) (mass hT) := preserving hT
  exact K_of_pinsker he (measurable_pi_apply 0) (shift_gen (Alphabet T))
    (fun _ ha hz => pinsker hT ha hz)

end Flows.Billiards3D.Section.Polygon.Coding
end
