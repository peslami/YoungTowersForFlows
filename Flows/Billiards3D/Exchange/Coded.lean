import Flows.Billiards3D.Rectangles.Contraction
import Flows.Billiards3D.Exchange.Coding
import Flows.Billiards3D.Exchange.Product

/-! # Borel product chart for the canonical tested cylinder -/

open Set MeasureTheory Billiard3D Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam : ℝ} {n₀ N : ℕ}

/-- Inputs for the compact symbolic product.
Positivity concerns the section measure at the prescribed offset. -/
structure Coded (S : Projection T M) (z : Orbit T) (β : ℝ) (n₀ N : ℕ) (C lam : ℝ) : Prop where
  horizon : T.FiniteHorizon
  rates : PairRates T C lam
  exponent : 0 ≤ β
  product : z.ProductWords β n₀ N
  positive : 0 < flat S (Orbit.cylinder S z β n₀ N)

namespace Coded
open Orbit
variable [BorelSpace M] (d : Coded S z β n₀ N C lam)

/-- The Borel rectangle with literal past and future coordinates. -/
def block : Block S := by
  letI : MeasurableSpace (futures z β n₀ N) := borel _
  letI : MeasurableSpace (pasts z β n₀ N) := borel _
  have : BorelSpace (futures z β n₀ N) := ⟨rfl⟩
  have : BorelSpace (pasts z β n₀ N) := ⟨rfl⟩
  exact {
    Q := cylinder S z β n₀ N
    measurable := (compact_cylinder d.horizon S d.rates z d.exponent n₀ N).measurableSet
    positive := d.positive
    inside := by rintro _ ⟨w,_,he⟩; exact ⟨w,he⟩
    I := futures z β n₀ N
    J := pasts z β n₀ N
    chart := (Orbit.chart d.horizon S d.rates d.exponent d.product).toMeasurableEquiv }

/-- In q. -/
theorem inQ (p : d.block.I × d.block.J) : (d.block.orbitAt p).InQ z β n₀ N := by
  apply (cylinder_inQ d.horizon (S := S)).mp
  rw [Block.orbit_point]
  exact (d.block.chart p).property

/-- Point halves. -/
theorem point_halves (a : words z β n₀ N) :
    d.block.point (halves a) = (decode a).point S 0 :=
  congrArg Subtype.val (chart_halves d.horizon S d.rates d.exponent d.product a)

/-- Exists word. -/
theorem exists_word (p : d.block.I × d.block.J) :
    ∃ a : words z β n₀ N, halves a = p ∧ Agree (d.block.orbitAt p) (decode a) univ := by
  obtain ⟨a,ha⟩ := halves_surjective d.product p
  refine ⟨a,ha,agree_of_point d.horizon (S := S) ?_⟩
  rw [Block.orbit_point,← ha,d.point_halves]

/-- Equality of first coordinates is equivalent to full future agreement. -/
theorem same_first (p q : d.block.I × d.block.J) :
    p.1 = q.1 ↔ Agree (d.block.orbitAt p) (d.block.orbitAt q) (Ici 0) := by
  obtain ⟨a,ha,hp⟩ := d.exists_word p
  obtain ⟨b,hb,hq⟩ := d.exists_word q
  have hp' := hp.mono (subset_univ (Ici 0))
  have hq' := hq.mono (subset_univ (Ici 0))
  constructor
  · intro he
    refine hp'.trans (Agree.trans (Polygon.literal_agreement ?_) hq'.symm)
    have hh : rightWord a = rightWord b := by
      apply congrArg Subtype.val (show (halves a).1 = (halves b).1 by rw [ha,hb,he])
    intro i hi
    rw [decode_ball,decode_ball]
    simpa only [rightWord,Int.toNat_of_nonneg (mem_Ici.mp hi)] using congrFun hh i.toNat
  intro he
  have ht := (decode_canonical a).literal (decode_canonical b) (by simp : (0:ℤ) ∈ Ici 0)
    (hp'.symm.trans (he.trans hq'))
  rw [decode_ball,decode_ball] at ht
  rw [← ha,← hb]
  apply Subtype.ext
  exact funext (fun i : ℕ => ht (show (i:ℤ) ∈ Ici 0 by simp))

/-- Equality of second coordinates is equivalent to full past agreement. -/
theorem same_second (p q : d.block.I × d.block.J) :
    p.2 = q.2 ↔ Agree (d.block.orbitAt p) (d.block.orbitAt q) (Iic 0) := by
  obtain ⟨a,ha,hp⟩ := d.exists_word p
  obtain ⟨b,hb,hq⟩ := d.exists_word q
  have hp' := hp.mono (subset_univ (Iic 0))
  have hq' := hq.mono (subset_univ (Iic 0))
  constructor
  · intro he
    refine hp'.trans (Agree.trans (Polygon.literal_agreement ?_) hq'.symm)
    have hh : leftWord a = leftWord b := by
      apply congrArg Subtype.val (show (halves a).2 = (halves b).2 by rw [ha,hb,he])
    intro i hi
    rw [decode_ball,decode_ball]
    simpa only [leftWord,Int.toNat_of_nonneg (neg_nonneg.mpr (mem_Iic.mp hi)),neg_neg]
      using congrFun hh (-i).toNat
  intro he
  have ht := (decode_canonical a).literal (decode_canonical b) (by simp : (0:ℤ) ∈ Iic 0)
    (hp'.symm.trans (he.trans hq'))
  rw [decode_ball,decode_ball] at ht
  rw [← ha,← hb]
  apply Subtype.ext
  exact funext (fun i : ℕ => ht (show -(i:ℤ) ∈ Iic 0 by simp))

end Coded
end Flows.Billiards3D.Section
end

/- Q1 and the common coordinates of visits in Q3. -/
open Set MeasureTheory Billiard3D Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z w : Orbit T} {β C lam : ℝ} {n₀ N : ℕ} (d : Coded S z β n₀ N C lam)

/-- Q1 from the sole upper measure bound of the exchange estimate. -/
theorem product_of_exchange {K : ℝ} (hk : 1 ≤ K)
    (hex : let m := (flat S).comap d.block.point
           (m.prod m).map exchange ≤ ENNReal.ofReal K • m.prod m) :
    ∃ H, d.block.Q1 H K :=
  d.block.product_of_exchange (flat_one d.horizon S) hk
    (fun x y v => (d.same_first (x,y) (x,v)).mp rfl)
    (fun y x v => (d.same_second (x,y) (v,y)).mp rfl) hex

/-- Visited. -/
theorem visited (w : Orbit T) (i : ℤ) :
    w.point S i ∈ d.block.Q ↔ (w.shift i).InQ z β n₀ N := by
  have hh : (w.shift i).point S 0 = w.point S i := by
    change S.project (T.flow _ (w.col (i+0))) = S.project (T.flow _ (w.col i))
    rw [add_zero]
  rw [← hh]
  exact cylinder_inQ d.horizon

/-- Represent. -/
theorem represent {i : ℤ} (h : w.point S i ∈ d.block.Q) :
    ∃ p, d.block.point p = w.point S i ∧ Agree (d.block.orbitAt p) (w.shift i) univ := by
  obtain ⟨p,hp⟩ := d.block.chart.surjective ⟨_,h⟩
  have he : d.block.point p = w.point S i := congrArg Subtype.val hp
  refine ⟨p,he,agree_of_point d.horizon (S := S) ?_⟩
  rw [Block.orbit_point,he]
  change S.project (T.flow _ (w.col i)) = S.project (T.flow _ (w.col (i+0)))
  rw [add_zero]

/-- Earlier visits have the same past coordinate. -/
theorem earlier (y : d.block.J) (x x' : d.block.I) (i : ℤ) (hi : i ≤ 0)
    (h : (d.block.orbitAt (x,y)).point S i ∈ d.block.Q) :
    ∃ v l l', d.block.point (l,v) = (d.block.orbitAt (x,y)).point S i ∧
      d.block.point (l',v) = (d.block.orbitAt (x',y)).point S i := by
  have ha := (d.same_second (x,y) (x',y)).mp rfl
  have hu := (d.visited _ i).mpr ((d.inQ _).earlier (d.inQ _) d.exponent ha hi
    ((d.visited _ i).mp h))
  obtain ⟨p,hp,hp'⟩ := d.represent h
  obtain ⟨q,hq,hq'⟩ := d.represent hu
  have he : p.2 = q.2 := (d.same_second p q).mpr
    ((hp'.mono (subset_univ _)).trans ((ha.shift i (fun _ hj => add_nonpos hi hj)).trans
      (hq'.symm.mono (subset_univ _))))
  exact ⟨p.2,p.1,q.1,hp,by rw [he]; exact hq⟩

/-- Later visits have the same future coordinate. -/
theorem later (x : d.block.I) (y y' : d.block.J) (i : ℤ) (hi : 0 ≤ i)
    (h : (d.block.orbitAt (x,y)).point S i ∈ d.block.Q) :
    ∃ u v v', d.block.point (u,v) = (d.block.orbitAt (x,y)).point S i ∧
      d.block.point (u,v') = (d.block.orbitAt (x,y')).point S i := by
  have ha := (d.same_first (x,y) (x,y')).mp rfl
  have hu := (d.visited _ i).mpr ((d.inQ _).later (d.inQ _) d.exponent ha hi
    ((d.visited _ i).mp h))
  obtain ⟨p,hp,hp'⟩ := d.represent h
  obtain ⟨q,hq,hq'⟩ := d.represent hu
  have he : p.1 = q.1 := (d.same_first p q).mpr
    ((hp'.mono (subset_univ _)).trans ((ha.shift i (fun _ hj => add_nonneg hi hj)).trans
      (hq'.symm.mono (subset_univ _))))
  exact ⟨p.1,p.2,q.2,hp,by rw [he]; exact hq⟩

/-- Agreement of return times and returned coordinates.
Interchanging the two initial points gives the reverse implication. -/
theorem q3 : d.block.Q3 :=
  ⟨fun y x x' n _ => d.earlier y x x' _ (by omega),
    fun x y y' n _ => d.later x y y' _ (by omega)⟩

end Flows.Billiards3D.Section.Coded
end
