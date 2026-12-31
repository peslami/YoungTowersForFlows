import Flows.Billiards3D.Tiles.TileSubsquare

/-! # TileTwoMarginals -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane}
variable {c D w C : ℝ} {H : A.I × A.J → ℝ}

/-- Starting from the three flat mass bounds, obtain
both normalized marginal bounds for one pair of subsquares.
The two side lengths are independent. -/
theorem two_marginals [IsFiniteMeasure (flat S)] {I : Set A.I} {J : Set A.J}
    {u v u' v' : Plane} {d' : ℝ}
    (hq : A.Q1 H C) (hC : 1 ≤ C) (hc : 0 < c) (hD : 0 < D) (hb : 0 < b)
    (hi : MeasurableSet I) (hj : MeasurableSet J) (hx : Measurable X) (hy : Measurable Y)
    (hs : Subsquare u b u' d) (ht : Subsquare v b v' d')
    (hm : (flat S).real (A.point '' box I J X Y u v b b) ∈ Icc (c*b^4) (D*b^4))
    (hm₁ : (flat S).real (A.point '' box I J X Y u' v d b) ∈ Icc (c*(d^2*b^2)) (D*(d^2*b^2)))
    (hm₂ : (flat S).real (A.point '' box I J X Y u v' b d') ∈
      Icc (c*(b^2*d'^2)) (D*(b^2*d'^2))) :
    let F := I ∩ X ⁻¹' square u b
    let P := J ∩ Y ⁻¹' square v b
    (0 < A.first.real F ∧ ((A.first F)⁻¹ • A.first.restrict F).real (I ∩ X ⁻¹' square u' d) ∈
      Icc (c/D/C^2 * (d/b)^2) (D/c*C^2 * (d/b)^2)) ∧
    (0 < A.second.real P ∧ ((A.second P)⁻¹ • A.second.restrict P).real (J ∩ Y ⁻¹' square v' d') ∈
      Icc (c/D/C^2 * (d'/b)^2) (D/c*C^2 * (d'/b)^2)) := by
  obtain ⟨hf,hf',h₁⟩ := restrictions hi hx hs
  obtain ⟨hp,hp',h₂⟩ := restrictions hj hy ht
  obtain ⟨hm',hr⟩ := relative hc hD hb hm hm₁
  rw [mul_comm (b^2) (d'^2)] at hm₂
  have hr' := (relative hc hD hb hm hm₂).2
  exact ⟨future hq hC (div_nonneg hc.le hD.le) (div_nonneg hD.le hc.le)
    (sq_nonneg _) hf hp hf' h₁ hm' hr,
    past hq hC (div_nonneg hc.le hD.le) (div_nonneg hD.le hc.le)
    (sq_nonneg _) hf hp hp' h₂ hm' hr'⟩

end Flows.Billiards3D.Section.Tiles
