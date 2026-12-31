import Flows.Billiards3D.Exchange.SwapTable

/-! # Finite exchange over a prescribed central lift

The comparison is stated for measurable sets. The input pair is almost
everywhere over one ball. The target contains the switched pairs admitting
regular extensions. The endpoint change of variables supplies such extensions
almost everywhere for the permuted area measure. No choice of an orbit
extension enters the measurable test.
-/

open Set Billiard3D Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature

variable {T : Table}

/-- The translated representative on the shifted collision section. -/
def midState (w : Orbit T) := periodic w.ball (w.col 0)

/-- The finite word can be replaced by any extension of the same middle label. -/
theorem midState_eq {a : Word T} {n : ℕ} {w : Orbit T} (hw : Matches a n w) :
    midState w = periodic a (w.col 0) := by
  have h₀ : Inside (some n) 0 := inside_iff.mpr (by simp)
  rw [midState, periodic, periodic, hw _ h₀]

/-- Exchange domination without a prescribed common word beyond the middle ball.
The switched target windows are disjoint by reconstruction of both input patterns. -/
theorem finite_domination (hT : T.FiniteHorizon) {n : ℕ} (hn : 0 < n) {o : Label T}
    {A B : Set ((E3 × E3) × (E3 × E3))} {K : ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hc : ∀ᵐ p ∂(T.muFlat (offset T)).prod (T.muFlat (offset T)), p ∈ A →
      overBall o p.1 ∧ overBall o p.2)
    (h : ∀ w u : Orbit T, w.ball 0 = o → u.ball 0 = o → (midState w,midState u) ∈ A →
      (∃ p, Crossed (some n) w u p) ∧ (∃ p, Crossed (some n) u w p) ∧
      ∀ x y : Orbit T, Swapped w u n x → Swapped u w n y →
        (midState x,midState y) ∈ B ∧
        endDensity w n * endDensity u n ≤ K * (endDensity x n * endDensity y n)) :
    let μ := (T.muFlat (offset T)).prod (T.muFlat (offset T))
    μ A ≤ ENNReal.ofReal K * μ B := by
  classical
  let F (a : Word T) := Classical.choice (end_formula hT n hn a)
  refine sum_words hT hn F hA hB hc ?_
  intro a b ha hb w u hw hu hmem
  have h₀ : Inside (some n) 0 := inside_iff.mpr (by simp)
  rw [← midState_eq hw, ← midState_eq hu] at hmem
  obtain ⟨hp,hq,hr⟩ := h w u ((hw _ h₀).trans ha) ((hu _ h₀).trans hb) hmem
  refine ⟨crossed_range hT hw hu hp, crossed_range hT hu hw hq, ?_⟩
  intro x y hx hy he
  obtain ⟨hx',hy'⟩ := swapped_of_positions hw hu hx hy he
  rw [← midState_eq hx, ← midState_eq hy]
  exact hr x y hx' hy'

end Flows.Billiards3D.Section.Polygon
end
