import Flows.Billiards3D.Tiles.TileInclusions
import Flows.Billiards3D.Tiles.TileRelative

/-! # TileSubsquare -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane}
variable {c D w C : ℝ} {H : A.I × A.J → ℝ}

/-- A subsquare is given by its lower corner
and side, with both endpoints in each coordinate interval. -/
def Subsquare (u : Plane) (b : ℝ) (v : Plane) (d : ℝ) :=
  ∀ i, u i ≤ v i ∧ v i + d ≤ u i + b

/-- Both the half-open squares and their open
doubles respect containment. -/
theorem Subsquare.nested {u v : Plane} (h : Subsquare u b v d) :
    square v d ⊆ square u b ∧ wide v d ⊆ wide u b := by
  constructor
  · exact fun _ hx i => ⟨(h i).1.trans (hx i).1,(hx i).2.trans_le (h i).2⟩
  intro x hx i
  constructor <;> linarith only [(h i).1,(h i).2,(hx i).1,(hx i).2]

/-- A square and its subsquare give nested measurable
restrictions of the projected set. -/
theorem restrictions {V : Type} [MeasurableSpace V] {I : Set V} {F : V → Plane}
    {u v : Plane} (hi : MeasurableSet I) (hf : Measurable F) (h : Subsquare u b v d) :
    MeasurableSet (I ∩ F ⁻¹' square u b) ∧ MeasurableSet (I ∩ F ⁻¹' square v d) ∧
      I ∩ F ⁻¹' square v d ⊆ I ∩ F ⁻¹' square u b :=
  ⟨hi.inter ((square_measurable u b).preimage hf),
    hi.inter ((square_measurable v d).preimage hf),
    fun _ hv => ⟨hv.1,h.nested.1 hv.2⟩⟩

end Flows.Billiards3D.Section.Tiles
