import Flows.Billiards3D.Rectangles.SmallDisplacement
import Flows.Billiards3D.Rectangles.SmallComplete

/-! # SmallGeometry -/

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

namespace SlopeData
variable {β b s lam D R e κ a K : ℝ} {G : A.I × A.J → ℝ}

/-- For a cube with one reference point,
the estimates on whole sides give the local geometry in Q7.
The first coordinate is read on the reference past and the
second on the reference future. -/
theorem geometry (d : Control T) (U : Chart S K) (p : Coordinates)
    (hU : A.Q ⊆ U.domain) (f : Local K) {x₀ : A.I} {y₀ : A.J}
    (hI : I = Prod.fst '' A.patch U p e) (hJ : J = Prod.snd '' A.patch U p e)
    (hx₀ : x₀ ∈ I) (hy₀ : y₀ ∈ J)
    (h : A.SlopeData z I J β b r t)
    (hs : A.Sides z I J (fun w => f.coord (U.coord (A.point w))) s)
    (hc : Angles.Size d z C) (h₁ : A.Q1 G a)
    (ha : Alignment T lam β b D) (hb : 0 < b) (hD : D ≤ R) (hR : 1 ≤ R)
    (he : 0 < e) (he' : e ≤ 1) (hκ : κ ∈ Ioc (0:ℝ) 1)
    (hr : r ≤ R*e) (ht : t ≤ R*e^(1+κ)) (hu : 3*s ≤ R*e^(1+κ))
    (hw : 3*s + 2*C*r ≤ R*e) (hk : s ≤ K*e^(1+κ)) (hK : 40*R^4 ≤ K) :
    A.geometry U κ e p := by
  subst I J
  refine ⟨f,(fun x => (f.coord (U.coord (A.point (x,y₀)))).1),
    (fun y => (f.coord (U.coord (A.point (x₀,y)))).2),⟨y₀,hy₀,fun _ => rfl⟩,⟨x₀,hx₀,fun _ => rfl⟩,
    fun x hx y hy => ⟨hU (A.chart (x,y)).property,(hs.separate hx hy hx₀ hy₀).trans hk⟩,
    fun x hx x' hx' y hy v hv => ?_⟩
  exact (h.displacement d hs hc h₁ ha hb hD hR he he' hκ hr ht hu hw hx hx' hy hv hx₀ hy₀).trans
    (mul_le_mul_of_nonneg_right hK (by positivity))

end SlopeData

end Block

end Flows.Billiards3D.Section
