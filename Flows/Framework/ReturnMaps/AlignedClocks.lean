module

public import Flows.Framework.ReturnMaps.Alignment

/-! # The two return clocks

A change of origin adds the terminal displacement and subtracts the
initial displacement. Additivity and the alignment cocycles show that
the resulting clocks have the required dependence on coordinates.
-/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework
variable {X Y M ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace M]
    {ψ : BorelFlow M}
variable {D : RectangleReturn ψ X Y ι}

namespace RectangleReturn

/-- Adjusted time. The displacement is a
function on the whole rectangle. -/
noncomputable def adjusted (D : RectangleReturn ψ X Y ι) (a : X × Y → ℝ)
    (p : X × Y) : ℝ := D.t p + a (D.R p) - a p

/-- Measurable clock. Both endpoints are obtained
by composition with measurable maps. -/
theorem measurable_adjusted (D : RectangleReturn ψ X Y ι) {a : X × Y → ℝ}
    (ha : Measurable a) : Measurable (D.adjusted a) :=
  (D.time_measurable.add (ha.comp D.map_measurable)).sub ha

/-- Adjusted return. The time is signed and the
calculation uses the full real action. -/
theorem adjusted_return (D : RectangleReturn ψ X Y ι) (a : X × Y → ℝ) (i : ι)
    (x : X) (hx : x ∈ D.strip i) (y : Y) :
    ψ.act (D.adjusted a (x,y)) (ψ.act (a (x,y)) (D.point (x,y))) =
      ψ.act (a (D.R (x,y))) (D.point (D.R (x,y))) := by
  rw [adjusted,← ψ.add,sub_add_cancel,add_comm,ψ.add,D.returns i x hx y]

end RectangleReturn

namespace Alignment
variable (H : Alignment D)

/-- Stable clock on a plaque. Compare points with
the same future before and after return. -/
theorem same_future (i : ι) (x : X) (hx : x ∈ D.strip i) (y v : Y) :
    D.adjusted H.A (x,y) = D.adjusted H.A (x,v) := by
  unfold RectangleReturn.adjusted A
  rw [D.branch i x hx,D.branch i x hx]
  dsimp only
  linarith only [H.stable_add x H.y₀ y v,
    H.stable_add (D.F x) H.y₀ (D.e i y) (D.e i v),H.stable_return i x hx y v]

/-- Unstable clock on a strip. Compare two futures
in the same strip while holding the past fixed. -/
theorem same_past (i : ι) (x z : X) (hx : x ∈ D.strip i) (hz : z ∈ D.strip i) (y : Y) :
    D.adjusted H.U (x,y) = D.adjusted H.U (z,y) := by
  unfold RectangleReturn.adjusted U
  rw [D.branch i x hx,D.branch i z hz]
  dsimp only
  linarith only [H.unstable_add y H.x₀ x z,
    H.unstable_add (D.e i y) H.x₀ (D.F x) (D.F z),H.unstable_return i x z hx hz y]

/-- Stable clock. Evaluate at the reference
past on each stable plaque. -/
noncomputable def timeS (x : X) : ℝ := D.adjusted H.A (x,H.y₀)

/-- Reference future on a strip. Empty strips
impose no return constraint. -/
noncomputable def reference (i : ι) : X := by
  classical
  exact if h : (D.strip i).Nonempty then h.choose else H.x₀

/-- Unstable clock. Use one future in the strip
for all pasts. -/
noncomputable def timeU (i : ι) (y : Y) : ℝ := D.adjusted H.U (H.reference i,y)

/-- Both measurable clocks. No measurable selection
over an uncountable family of strips is needed. -/
theorem clocks : Measurable H.timeS ∧ ∀ i, Measurable (H.timeU i) :=
  ⟨(D.measurable_adjusted H.measurable_offsets.1).comp
     (measurable_id.prodMk (measurable_const (a := H.y₀))),
    fun i => (D.measurable_adjusted H.measurable_offsets.2).comp
     ((measurable_const (a := H.reference i)).prodMk measurable_id)⟩

/-- Clock formulas. At an arbitrary strip point each
clock is the total section time corrected by its own displacement. -/
theorem formulas (i : ι) (x : X) (hx : x ∈ D.strip i) (y : Y) :
    H.timeS x = D.adjusted H.A (x,y) ∧ H.timeU i y = D.adjusted H.U (x,y) := by
  have hn : (D.strip i).Nonempty := ⟨x,hx⟩
  have hm : H.reference i ∈ D.strip i := by
    rw [reference,dite_eq_left hn]
    exact hn.choose_spec
  exact ⟨H.same_future i x hx H.y₀ y,H.same_past i _ x hm hx y⟩

/-- Full return identities. The last identity is an
equality of real times, even on orbits with a period. -/
theorem returns (i : ι) (x : X) (hx : x ∈ D.strip i) (y : Y) :
    ψ.act (H.timeS x) (H.stable (x,y)) = H.stable (D.F x,D.e i y) ∧
    ψ.act (H.timeU i y) (H.unstable (x,y)) = H.unstable (D.F x,D.e i y) ∧
    H.timeS x = H.timeU i y + H.shift (D.F x) (D.e i y) - H.shift x y := by
  obtain ⟨hs,hu⟩ := H.formulas i x hx y
  rw [hs,hu,← D.branch i x hx y]
  refine ⟨D.adjusted_return _ i x hx y,D.adjusted_return _ i x hx y,?_⟩
  unfold RectangleReturn.adjusted shift
  rw [D.branch i x hx y]
  ring

end Alignment
end Flows.Framework
