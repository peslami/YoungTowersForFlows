module

public import Flows.Anosov.Geometry.HeightsEndpoint

/-! # Height changes along strong sides -/

@[expose] public section
open Set
noncomputable section
namespace Flows.Anosov.Flow.Heights
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}
    (R : Heights A b) {p q : M} {x y x' v : ℝ}

/-- For Lemma 11.5. Preservation on strong unstable sides.
Keep the second coordinate and the unstable height fixed. -/
theorem unstable (hx : x ∈ R.I) (hy : y ∈ R.J) (hx' : x' ∈ R.I)
    (h : StrongSide b A.unstable p q (x,y) (x',v)) :
    v = y ∧ R.unstableHeight q = R.unstableHeight p := by
  obtain rfl : v = y := h.second R.adapted
  have he := (R.adapted.strong_integral (fun _ => le_sup_right) h).2
  rw [integral_x] at he
  refine ⟨rfl,?_⟩
  obtain ⟨hu,hv⟩ := h.ends
  simp only [unstableHeight,hv,hu,u]
  linarith only [he,R.regular.unstable (h := R.h) (b := R.d) R.ha hx hx' hy]

/-- Change on strong stable sides.
Keep the first coordinate and stable height fixed and compute the change of unstable height. -/
theorem stable (hx : x ∈ R.I) (hy : y ∈ R.J) (hv : v ∈ R.J)
    (h : StrongSide b A.stable p q (x,y) (x',v)) :
    x' = x ∧ R.stableHeight q = R.stableHeight p ∧
      R.unstableHeight q = R.unstableHeight p + (R.D x v - R.D x y) := by
  obtain rfl : x' = x := h.first R.adapted
  obtain ⟨hu,hw⟩ := h.ends
  have hh : R.stableHeight q = R.stableHeight p := by
    have he := (R.adapted.strong_integral (fun _ => le_sup_left) h).2
    rw [integral_y] at he
    simp only [stableHeight,hw,hu,s]
    linarith only [he,R.regular.stable (h := R.h) (a := R.a) R.hd hx hy hv]
  refine ⟨rfl,hh,?_⟩
  simp only [relation,hw,hu] at hh
  linarith only [hh]

end Flows.Anosov.Flow.Heights
