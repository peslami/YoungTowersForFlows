import Flows.Billiards3D.Rectangles.SmallProjection

/-! # SmallComplete -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {K C D γ a κ e : ℝ}

/-- The coordinate and displacement conclusions
of Q7 on the full product of the two projections. -/
def geometry (A : Block S) {K : ℝ} (U : Chart S K) (κ e : ℝ) (p : Coordinates) :=
  let I := Prod.fst '' A.patch U p e
  let J := Prod.snd '' A.patch U p e
  ∃ (f : Local K) (X : A.I → Plane) (Y : A.J → Plane),
    (∃ y ∈ J, ∀ x, X x = (f.coord (U.coord (A.point (x,y)))).1) ∧
    (∃ x ∈ I, ∀ y, Y y = (f.coord (U.coord (A.point (x,y)))).2) ∧
    (∀ x ∈ I, ∀ y ∈ J, A.point (x,y) ∈ U.domain ∧
      dist (f.coord (U.coord (A.point (x,y)))) (X x,Y y) ≤ K * e^(1+κ)) ∧
    (∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J, ∀ v ∈ J,
      |A.circuit x x' y v + inner ℝ (X x' - X x) (Y v - Y y)| ≤ K * e^(2+κ))

/-- The test at a single point of the cube gives
the required density factors on the product of the projections. -/
theorem complete_cube {U : Chart S K} {p : Coordinates} {z : A.I × A.J} {m : ℕ}
    (hU : A.Q ⊆ U.domain) (hK : 1 ≤ K) (he : 0 < e)
    (h₁ : A.Q1 H C) (h₆ : A.Q6 H γ D) (hc : 1 ≤ C) (hK' : C*C ≤ K)
    (hz : z ∈ A.patch U p e)
    (ht : ∀ w : regular S, dist (A.point z) w.val ≤ 2*K*e →
      Agree (A.orbitAt z) (orbit S w) (Icc (-(m:ℤ)) m))
    (hm : D * exp (-γ*m) ≤ K * e^κ) (hg : A.geometry U κ e p) :
    A.SmallCube H U κ e p := by
  have ha := projection hU hK he h₁ hz ht
  obtain ⟨f,g,hf,hg',hb,hb',hu⟩ := factors h₁ h₆ hc hK' z.2 ha hm
  obtain ⟨L,X,Y,hx,hv,hy,hd⟩ := hg
  refine ⟨L,X,Y,f,g,hx,hv,hy,hd,hf,hg',fun x _ => hb x,fun y _ => hb' y,?_⟩
  exact fun w hw => hu _ hw.1 w.2

end Flows.Billiards3D.Section.Block
