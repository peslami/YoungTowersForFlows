import Flows.Billiards3D.TangentDirections.PencilArea

/-! # Simultaneous exclusion of a second marked contact -/
open Billiard3D Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "X" => E3 × E3
variable {x v : X} {n p q y : E3} {r t l : ℝ}

open MeasureTheory Set
variable {T : Table}

def wall (b : Label T) := (T.ctr b.1 b.2,T.radius b.1)

def Single (T : Table) (a : E3) (ρ : ℝ) (x : X) : Prop :=
  ∀ w : List (Label T), ∀ c : Label T, Avoid a ρ (w.map wall) (T.ctr c.1 c.2) (T.radius c.1) x

/-- Both signs and all finite lists, including an empty intervening list.
The direction reversal is the sphere isometry used in the line measure. -/
theorem isolated (T : Table) (a : E3) (ρ : ℝ) :
    ∀ᵐ x ∂area.prod (volume : Measure E3), Single T a ρ x ∧ Single T a ρ (-x.1,x.2) := by
  have hs : ∀ᵐ x ∂area.prod (volume : Measure E3), Single T a ρ x :=
    ae_all_iff.mpr fun w => ae_all_iff.mpr fun c =>
      ae_avoid a ρ (w.map wall) _ (T.radius_pos c.1)
  have hn : MeasurePreserving (fun p : E3 => -p) area area := by
    refine ⟨measurable_neg,Measure.ext fun s h => ?_⟩
    rw [Measure.map_apply measurable_neg h,← lintegral_indicator_one h,
      ← lintegral_indicator_one (measurable_neg h),
      ← lintegral_area_isometry (LinearIsometryEquiv.neg ℝ) (measurable_one.indicator h)]
    rfl
  exact hs.and ((hn.prod (MeasurePreserving.id volume)).quasiMeasurePreserving.ae hs)

end Flows.Billiards3D.Section.Polygon.Pencil
end
