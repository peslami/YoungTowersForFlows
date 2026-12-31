module

public import Flows.Anosov.Equilibrium.AppendixOverlapIntegral
public import Flows.Anosov.Scales.ScalesProjectionTime

/-! # Relative heights on a projected rectangle -/

@[expose] public section
open Set Real MeasureTheory Function Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flow Passage Relative Visits Equilibrium
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U V : Passage.Box A} {T r x y z w : ℝ} {p : ℝ × ℝ}
local notation "f" => firstMap A U.b V.b T (p,0)
local notation "g" => secondMap A U.b V.b T (p,0)

/-- Relative unstable height.
The shift for the backward flow is measured from the second strong origin. -/
def unstableChange (U V : Passage.Box A) (T : ℝ) (p : ℝ × ℝ) (x y : ℝ) :=
  (outer_origin U).u x y + projected_height U V T x y - T -
    (outer_origin V).u (firstMap A U.b V.b T (p,0) x) (secondMap A U.b V.b T (p,0) y)

/-- Relative stable height.
For the forward flow use the opposite order of subtraction. -/
def stableChange (U V : Passage.Box A) (T : ℝ) (p : ℝ × ℝ) (x y : ℝ) :=
  (outer_origin V).s (firstMap A U.b V.b T (p,0) x) (secondMap A U.b V.b T (p,0) y) +
    T - projected_height U V T x y - (outer_origin U).s x y

/-- Projected labels.
Both coordinate neighborhoods are contained in the prescribed label squares. -/
structure LabelProjection (U V : Passage.Box A) (T : ℝ) (p : ℝ × ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  flight : Projects U V T p r
  left : ball p.1 r ⊆ Relative.labels U
  right : ball p.2 r ⊆ Relative.labels U
  first : MapsTo (firstMap A U.b V.b T (p,0)) (ball p.1 r) (Relative.labels V)
  second : MapsTo (secondMap A U.b V.b T (p,0)) (ball p.2 r) (Relative.labels V)

namespace LabelProjection
variable (H : LabelProjection U V T p r)
include H

/-- The unstable height difference is constant along each horizontal.
Integrate the first coefficient in the projected chart. -/
theorem fixed_horizontal (hx : x ∈ ball p.1 r) (hz : z ∈ ball p.1 r) (hy : y ∈ ball p.2 r) :
    unstableChange U V T p x y = unstableChange U V T p z y := by
  let R := outer_origin U
  let S := outer_origin V
  have hu := R.regular.unstable (b := R.d) (h := R.h) R.ha (H.left hx) (H.left hz) (H.right hy)
  have hv := S.regular.unstable (b := S.d) (h := S.h) S.ha (H.first hx) (H.first hz) (H.second hy)
  unfold unstableChange Heights.u
  rw [H.flight.horizontal hx hz hy] at hu
  linarith only [hu,hv]

/-- The stable height difference is constant along each vertical.
Integrate the second coefficient in the projected chart. -/
theorem fixed_vertical (hx : x ∈ ball p.1 r) (hy : y ∈ ball p.2 r) (hw : w ∈ ball p.2 r) :
    stableChange U V T p x y = stableChange U V T p x w := by
  let R := outer_origin U
  let S := outer_origin V
  have hu := R.regular.stable (a := R.a) (h := R.h) R.hd (H.left hx) (H.right hy) (H.right hw)
  have hv := S.regular.stable (a := S.a) (h := S.h) S.hd (H.first hx) (H.second hy) (H.second hw)
  unfold stableChange Heights.s
  rw [H.flight.vertical hx hy hw] at hu
  linarith only [hu,hv]

end LabelProjection
end Flows.Anosov.Scales
