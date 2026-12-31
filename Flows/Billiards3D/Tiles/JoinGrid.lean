import Flows.Billiards3D.Tiles.JoinTransferMetric
import Flows.Billiards3D.Tiles.TileRegion

/-! # The coordinate estimates on one selected product -/

open Billiard3D Set Real
noncomputable section
namespace Flows.Billiards3D.Section.Block
open Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K₀ K κ e b : ℝ} {A : Block S} {U : Chart S K₀}
    {X : A.I → Plane} {Y : A.J → Plane} {u v : Plane} {I : Set A.I} {J : Set A.J}

/-- Local product in the two coordinate squares.
The coordinates are the ones used in the two square restrictions. -/
structure Grid (A : Block S) (U : Chart S K₀) (K κ e b : ℝ)
    (X : A.I → Plane) (Y : A.J → Plane) (u v : Plane) (I : Set A.I) (J : Set A.J) : Prop where
  chart : 1 ≤ K₀
  scale : K₀ ≤ K
  first : ∀ x ∈ I, X x ∈ square u b
  second : ∀ y ∈ J, Y y ∈ square v b
  coordinates : ∃ f : Local K₀, ∀ x ∈ I, ∀ y ∈ J, A.point (x,y) ∈ U.domain ∧
    dist (f.coord (U.coord (A.point (x,y)))) (X x,Y y) ≤ K * e^(1+κ)
  estimate : ∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J, ∀ z ∈ J,
    |A.circuit x x' y z + inner ℝ (X x' - X x) (Y z - Y y)| ≤ K * e^(2+κ)

/-- Restricting the two projections as in the tile construction. -/
theorem grid_of_patch (q : Coordinates) (f : Local K₀) (hk : 1 ≤ K₀) (hK : K₀ ≤ K)
    (hc : ∀ x ∈ Prod.fst '' A.patch U q e, ∀ y ∈ Prod.snd '' A.patch U q e,
      A.point (x,y) ∈ U.domain ∧
      dist (f.coord (U.coord (A.point (x,y)))) (X x,Y y) ≤ K * e^(1+κ))
    (ht : ∀ x ∈ Prod.fst '' A.patch U q e, ∀ x' ∈ Prod.fst '' A.patch U q e,
      ∀ y ∈ Prod.snd '' A.patch U q e, ∀ z ∈ Prod.snd '' A.patch U q e,
      |A.circuit x x' y z + inner ℝ (X x' - X x) (Y z - Y y)| ≤ K * e^(2+κ))
    (u v : Plane) (b : ℝ) :
    A.Grid U K κ e b X Y u v
      ((Prod.fst '' A.patch U q e) ∩ X ⁻¹' square u b)
      ((Prod.snd '' A.patch U q e) ∩ Y ⁻¹' square v b) :=
  ⟨hk,hK,fun _ hx => hx.2,fun _ hy => hy.2,⟨f,fun x hx y hy => hc x hx.1 y hy.1⟩,
    fun x hx x' hx' y hy z hz => ht x hx.1 x' hx'.1 y hy.1 z hz.1⟩

namespace Grid
variable (g : A.Grid U K κ e b X Y u v I J)
include g

/-- Metric bounds at fixed past. -/
theorem metric {x x' : A.I} {y : A.J} (hx : x ∈ I) (hx' : x' ∈ I)
    (hy : y ∈ J) :
    dist (X x) (X x') ≤ K^2 * dist (A.point (x,y)) (A.point (x',y)) + 2*K*e^(1+κ) ∧
      dist (A.point (x,y)) (A.point (x',y)) ≤ K^2 * (dist (X x) (X x') + 2*K*e^(1+κ)) := by
  obtain ⟨f,hf⟩ := g.coordinates
  obtain ⟨hp,hq⟩ := hf x hx y hy
  obtain ⟨hp',hq'⟩ := hf x' hx' y hy
  exact f.horizontal U g.chart g.scale ⟨hp,regular_subset S (A.point_regular _)⟩
    ⟨hp',regular_subset S (A.point_regular _)⟩ hq hq'

/-- Changing the past within a single grid product. -/
theorem distance_change (hk : 1 ≤ K) (he : 0 < e) {x x' : A.I} {y z : A.J}
    (hx : x ∈ I) (hx' : x' ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    dist (A.point (x,z)) (A.point (x',z)) ≤
      C₈ K * (dist (A.point (x,y)) (A.point (x',y)) + e^(1+κ)) := by
  have ht := (g.metric hx hx' hy).1
  apply (g.metric hx hx' hz).2.trans
  have hp := zero_le_one.trans hk
  have ha : 0 ≤ K^4 * e^(1+κ) := by positivity
  have hb : 0 ≤ 4*K^3 * dist (A.point (x,y)) (A.point (x',y)) := by positivity
  unfold C₈
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg K),ha,hb]

/-- Circuit estimate with the H5 distance. -/
theorem upper (hk : 1 ≤ K) (he : 0 < e) (hb : 0 ≤ b) (hle : b ≤ e)
    {x x' : A.I} {y z : A.J} (hx : x ∈ I) (hx' : x' ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    |A.circuit x x' y z| ≤
      (2*K^2+5*K)*(b*dist (A.point (x,y)) (A.point (x',y))+e^(2+κ)) := by
  have hd : dist (Y y) (Y z) ≤ 2*b := plane_bound (p := v) hb
    (fun i => Ico_subset_Icc_self (g.second y hy i))
    (fun i => Ico_subset_Icc_self (g.second z hz i))
  exact circuit_bound_of_horizontal hk dist_nonneg hb he hle
    (g.metric hx hx' hy).1 hd (g.estimate x hx x' hx' y hy z hz)

end Grid
end Flows.Billiards3D.Section.Block
