import Flows.Billiards3D.Rectangles.SmallSideCalc
import Flows.Billiards3D.Rectangles.SmallGeometry
import Flows.Billiards3D.Rectangles.SmallScales

/-! # SmallWhole -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

namespace Block
variable {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M} {A : Block S}
    {I : Set A.I} {J : Set A.J} {B : A.I × A.J → Coordinates}
    {z : Orbit T} {r t : ℝ}

variable {β b lam D e κ a K P : ℝ} {G : A.I × A.J → ℝ}
    {W : Window.Data T} {ref : Orbit T}

/-- A uniform bound on the chart constant
for every cube satisfying the slope and chord estimates.
The constant precedes the side length and the product. -/
theorem geometry_bound (hc : 2 ≤ C) (hp : 0 ≤ P) (D : ℝ) :
    ∃ L : ℝ, Angles.factor C ≤ L ∧
    ∀ K ≥ L, ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ κ ∈ Ioc (0:ℝ) 1,
    ∀ {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}
      {A : Block S} {z ref : Orbit T} {W : Window.Data T}
      {β b lam a : ℝ} {G : A.I × A.J → ℝ} (d : Control T)
      (hK : 3*(1+offset T) ≤ K) (p : Coordinates)
      (x₀ : A.I) (y₀ : A.J) (E : Set ℤ),
      let U := W.chart S hK
      let I := Prod.fst '' A.patch U p e
      let J := Prod.snd '' A.patch U p e
      W.F = Window.frames ref → A.Q ⊆ W.source S →
      x₀ ∈ I → y₀ ∈ J → Angles W.F z → Angles.Size d z C →
      A.Q1 G a → Alignment T lam β b D → 0 < b →
      (0:ℤ) ∈ E → (∀ x ∈ I, ∀ y ∈ J, Agree z (A.orbitAt (x,y)) E) →
      A.SlopeData z I J β b (P*e) (e^κ*(P*e)) → A.geometry U κ e p := by
  obtain ⟨R,L,hr,hd,hl,hs⟩ := choose_scales hc hp D
  refine ⟨max (Angles.factor C) L,le_max_left _ _,?_⟩
  intro K hk e he he' κ hκ T M _ _ S A z ref W β b lam a G d hK p x₀ y₀ E U I J
    hF hU hx hy hz hc' h₁ ha hb h₀ hw h
  obtain ⟨h₂,h₃,h₄,h₅,h₆⟩ := hs e he he' κ hκ
  obtain ⟨hu,hv⟩ := max_le_iff.mp hk
  have hh := SlopeData.sides d hF hU hK h hz hc' hu (U.coord (A.point (x₀,y₀))) h₀ hw
  exact SlopeData.geometry d U p hU _ rfl rfl hx hy h hh hc' h₁ ha hb hd hr he he' hκ
    h₂ h₃ h₄ h₅ (h₆.trans (mul_le_mul_of_nonneg_right hv (by positivity))) (hl.trans hv)

end Block

end Flows.Billiards3D.Section
