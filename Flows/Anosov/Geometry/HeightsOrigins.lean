module

public import Flows.Anosov.Geometry.HeightsSides
public import Flows.Anosov.Plante.CircuitRaise

/-! # Realization of both origins by strong sides -/

@[expose] public section
open Manifold Set
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}
    {p q : M} {u v : ℝ × ℝ} {t : ℝ}

/-- Endpoint of a lifted segment.
Evaluate the condition of staying in the box at the last parameter. -/
theorem Inside.last (h : A.Inside b u v t) : (v,A.advance b u v t) ∈ b.target := by
  simpa [side,advance] using h.stays 1 (right_mem_Icc.mpr zero_le_one)

section
open Heights
variable (R : Heights A b) {x y : ℝ}

/-- Reference point.
Start both routes at the specified point over the reference coordinates. -/
def Heights.initial := b.symm ((R.a,R.d),R.h)

/-- Admissibility of the two routes.
Require both lifted sides of each route to remain inside the chart. -/
def Heights.accessible (x y : ℝ) :=
  A.Inside b (R.a,R.d) (R.a,y) R.h ∧
  A.Inside b (R.a,y) (x,y) (A.advance b (R.a,R.d) (R.a,y) R.h) ∧
  A.Inside b (R.a,R.d) (x,R.d) R.h ∧
  A.Inside b (x,R.d) (x,y) (A.advance b (R.a,R.d) (x,R.d) R.h)

/-- Realization by strong sides.
Apply the lifted segment identities successively to both orders. -/
theorem Heights.routes (h : R.accessible x y) :
    (∃ p, StrongSide b A.stable R.initial p (R.a,R.d) (R.a,y) ∧
      StrongSide b A.unstable p (R.oU x y) (R.a,y) (x,y)) ∧
    (∃ q, StrongSide b A.unstable R.initial q (R.a,R.d) (x,R.d) ∧
      StrongSide b A.stable q (R.oS x y) (x,R.d) (x,y)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  refine ⟨⟨_,h₁.stable R.adapted rfl,?_⟩,⟨_,h₃.unstable R.adapted rfl,?_⟩⟩
  · have he := h₂.unstable R.adapted rfl
    rw [R.adapted.2.2.2.1 _ _ h₂.last] at he
    simp only [advance,height,integral_x,integral_y] at he ⊢
    exact he
  have he := h₄.stable R.adapted rfl
  rw [R.adapted.2.2.2.1 _ _ h₄.last] at he
  simp only [advance,height,integral_x,integral_y] at he ⊢
  exact he

end
end Flows.Anosov.Flow
