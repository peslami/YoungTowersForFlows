import Flows.Billiards3D.Tiles.JoinPrepared

/-! # Turning normalized restrictions into bounds on a product -/

open Billiard3D Real MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b κ δ c D : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {f : Local K} {X : A.I → Plane} {Y : A.J → Plane}
    {u v : Plane} {I : Set A.I} {J : Set A.J}

/-- Two subsquare estimates give one prepared product.
For one plane keep the full square of the other plane as its
subsquare. The same choices give positivity of both masses. -/
theorem Block.AtPatch.prepare [IsFiniteMeasure A.first] [IsFiniteMeasure A.second]
    (h : A.AtPatch U p κ e f X Y) (hb : δ/200 ≤ b)
    (hm : ∀ (u' v' : Plane) (d d' : ℝ), δ/200 ≤ d → δ/200 ≤ d' →
      Subsquare u b u' d → Subsquare v b v' d' →
      let L := Prod.fst '' A.patch U p e
      let R := Prod.snd '' A.patch U p e
      let F := L ∩ X ⁻¹' square u b
      let P := R ∩ Y ⁻¹' square v b
      (0 < A.first.real F ∧ ((A.first F)⁻¹ • A.first.restrict F).real (L ∩ X ⁻¹' square u' d) ∈
        Icc (c*(d/b)^2) (D*(d/b)^2)) ∧
      (0 < A.second.real P ∧ ((A.second P)⁻¹ • A.second.restrict P).real (R ∩ Y ⁻¹' square v' d') ∈
        Icc (c*(d'/b)^2) (D*(d'/b)^2))) :
    A.Prepared U κ e b δ c D X Y u v
      ((Prod.fst '' A.patch U p e) ∩ X ⁻¹' square u b)
      ((Prod.snd '' A.patch U p e) ∩ Y ⁻¹' square v b) := by
  have hu : Subsquare u b u b := fun _ => ⟨le_rfl,le_rfl⟩
  have hv : Subsquare v b v b := fun _ => ⟨le_rfl,le_rfl⟩
  obtain ⟨⟨hi,_⟩,hj,_⟩ := hm u v b b hb hb hu hv
  refine ⟨h.grid u v b, h.fst.inter (h.future (square_measurable _ _)),
    h.snd.inter (h.past (square_measurable _ _)), square_restrict h.future h.fst hi ?_,
    square_restrict h.past h.snd hj ?_⟩
  · exact fun u' d hd hs => (hm u' v d b hd hb hs hv).1.2
  exact fun v' d hd hs => (hm u v' b d hb hd hu hs).2.2

end Flows.Billiards3D.Section
