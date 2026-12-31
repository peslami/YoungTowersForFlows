import Flows.Billiards3D.Tiles.JoinGrid
import Flows.Billiards3D.Tiles.TileProjections
import Flows.Billiards3D.Rectangles.SmallBorel

/-! # One choice of coordinates for every product in a given patch -/

open Billiard3D Real MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b κ δ c D : ℝ} {U : Chart S K} {p : Coordinates}

/-- Measurable coordinates on both projections.
All products inside the patch use the same affine map and the same
coordinates. The constants are those of the Borel choice. -/
structure Block.AtPatch (A : Block S) (U : Chart S K) (p : Coordinates)
    (κ e : ℝ) (f : Local K) (X : A.I → Plane) (Y : A.J → Plane) : Prop where
  chart : 1 ≤ K
  scale : 0 < e
  fst : MeasurableSet (Prod.fst '' A.patch U p e)
  snd : MeasurableSet (Prod.snd '' A.patch U p e)
  future : Measurable X
  past : Measurable Y
  coordinates : ∀ x ∈ Prod.fst '' A.patch U p e, ∀ y ∈ Prod.snd '' A.patch U p e,
    A.point (x,y) ∈ U.domain ∧
    dist (f.coord (U.coord (A.point (x,y)))) (X x,Y y) ≤ 2*K * e^(1+κ)
  estimate : ∀ x ∈ Prod.fst '' A.patch U p e, ∀ x' ∈ Prod.fst '' A.patch U p e,
    ∀ y ∈ Prod.snd '' A.patch U p e, ∀ z ∈ Prod.snd '' A.patch U p e,
      |A.circuit x x' y z + inner ℝ (X x' - X x) (Y z - Y y)| ≤ 10*K^2 * e^(2+κ)

  first_reading : ∃ y ∈ Prod.snd '' A.patch U p e, ∀ x,
    X x = (f.coord (U.coord (A.point (x,y)))).1
  second_reading : ∃ x ∈ Prod.fst '' A.patch U p e, ∀ y,
    Y y = (f.coord (U.coord (A.point (x,y)))).2

/-- A common choice from Q7 on a nonempty coded patch. -/
theorem Coded.at_patch [BorelSpace M] {z : Orbit T} {β C lam : ℝ} {n₀ N : ℕ}
    (a : Coded S z β n₀ N C lam) {H : a.block.I × a.block.J → ℝ}
    (hk : 1 ≤ K) (hU : a.block.Q ⊆ U.domain)
    (he : 0 < e) (_he' : e ≤ 1) (_hκ : 0 < κ)
    (_hn : (a.block.patch U p e).Nonempty) (hc : a.block.SmallCube H U κ e p) :
    ∃ f X Y, a.block.AtPatch U p κ e f X Y := by
  obtain ⟨f,X,Y,_,_,⟨y₀,hy₀,hx⟩,⟨x₀,hx₀,hy⟩,h,g,_⟩ := hc
  have hp := zero_lt_one.trans_le hk
  obtain ⟨hi,hj⟩ := projections a hp hU p e
  obtain ⟨hm,hn⟩ := Block.measurable_axes hU hp.le f hx hy
  refine ⟨f,X,Y,hk,he,hi,hj,hm,hn,?_,?_,⟨y₀,hy₀,hx⟩,⟨x₀,hx₀,hy⟩⟩
  · intro x hi y hj
    exact ⟨(h x hi y hj).1,(h x hi y hj).2.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity))⟩
  intro x hi x' hi' y hj v hj'
  exact (g x hi x' hi' y hj v hj').trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [hk]) (by positivity))

end Flows.Billiards3D.Section
