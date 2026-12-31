module

public import Flows.Framework.Sections.SectionGridDivisions

/-! # Comparison of distances and temporal displacement -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)
open Set MeasureTheory Real
open scoped NNReal
noncomputable section
namespace Flows.Framework.SectionGrid
variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M}
    {d : ℕ} {K₀ K κ e b ρ E : ℝ}

/-- Upper bound for the change of past. -/
def pastFactor (K : ℝ) := K^4 + 4*K^3

/-- Separation in the first coordinate plane.
At a fixed past both product coordinates have the same second component. -/
theorem Affine.first_metric (f : Affine d K₀) (U : CoordinatesMap d S K₀) (hk : 1 ≤ K₀)
    (hK : K₀ ≤ K)
    {p q : M} (hp : p ∈ U.domain ∩ carrier S) (hq : q ∈ U.domain ∩ carrier S)
    {x x' y : Axis d}
    (hx : dist (f.coord (U.coord p)) (x,y) ≤ K*E)
    (hx' : dist (f.coord (U.coord q)) (x',y) ≤ K*E) :
    dist x x' ≤ K^2 * dist p q + 2*K*E ∧
      dist p q ≤ K^2 * (dist x x' + 2*K*E) := by
  obtain ⟨hu',hv'⟩ := U.compare hk f hp hq
  have hc := pow_le_pow_left₀ (zero_le_one.trans hk) hK 2
  have hu := hu'.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  have hv := hv'.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  have he : dist (x,y) (x',y) = dist x x' := by
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  have ht := dist_triangle4 (x,y) (f.coord (U.coord p)) (f.coord (U.coord q)) (x',y)
  rw [he,dist_comm (x,y)] at ht
  constructor
  · linarith only [ht,hx,hx',hu]
  apply hv.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have ht' := dist_triangle4 (f.coord (U.coord p)) (x,y) (x',y) (f.coord (U.coord q))
  rw [dist_comm (x',y),he] at ht'
  linarith only [ht',hx,hx']

variable {A : Region S} {U : CoordinatesMap d S K₀}
    {X : A.I → Axis d} {Y : A.J → Axis d} {u v : Fin d → ℝ} {I : Set A.I} {J : Set A.J}

namespace Region.Comparison
variable (g : A.Comparison U K κ e b X Y u v I J) (hS : admissible S ⊆ carrier S)
include g hS

/-- Metric bounds at fixed past. -/
theorem metric {x x' : A.I} {y : A.J} (hx : x ∈ I) (hx' : x' ∈ I)
    (hy : y ∈ J) :
    dist (X x) (X x') ≤ K^2 * dist (A.point (x,y)) (A.point (x',y)) + 2*K*e^(1+κ) ∧
      dist (A.point (x,y)) (A.point (x',y)) ≤ K^2 * (dist (X x) (X x') + 2*K*e^(1+κ)) := by
  obtain ⟨f,hf⟩ := g.coordinates
  obtain ⟨hp,hq⟩ := hf x hx y hy
  obtain ⟨hp',hq'⟩ := hf x' hx' y hy
  exact f.first_metric U g.chart g.scale ⟨hp,hS (A.inside (A.chart _).property)⟩
    ⟨hp',hS (A.inside (A.chart _).property)⟩ hq hq'

/-- Changing the past within a single grid product. -/
theorem across_pasts (hk : 1 ≤ K) (he : 0 < e) {x x' : A.I} {y z : A.J}
    (hx : x ∈ I) (hx' : x' ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    dist (A.point (x,z)) (A.point (x',z)) ≤
      pastFactor K * (dist (A.point (x,y)) (A.point (x',y)) + e^(1+κ)) := by
  have ht := (g.metric hS hx hx' hy).1
  apply (g.metric hS hx hx' hz).2.trans
  have hp := zero_le_one.trans hk
  have ha : 0 ≤ K^4 * e^(1+κ) := by positivity
  have hb : 0 ≤ 4*K^3 * dist (A.point (x,y)) (A.point (x',y)) := by positivity
  unfold pastFactor
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg K),ha,hb]

end Region.Comparison

/-- Countable base on the product.
The chart gives the countable base needed for joint measurability of
the distance, without requiring a countable base for the ambient space. -/
theorem CoordinatesMap.chart_countable (U : CoordinatesMap d S K₀) (hk : 1 ≤ K₀)
    (hS : admissible S ⊆ carrier S) (hU : A.Q ⊆ U.domain) :
    SecondCountableTopology A.Q := by
  let f : A.Q → Space d := fun x => U.coord x
  let c : ℝ≥0 := ⟨K₀,zero_le_one.trans hk⟩
  have hu (x : A.Q) : x.val ∈ U.domain ∩ carrier S :=
    ⟨hU x.property,hS (A.inside x.property)⟩
  have hf : LipschitzWith c f :=
    LipschitzWith.of_dist_le_mul fun x y => (U.bound _ (hu x) _ (hu y)).1
  have hg : AntilipschitzWith c f :=
    AntilipschitzWith.of_le_mul_dist fun x y => (U.bound _ (hu x) _ (hu y)).2
  exact (hg.isEmbedding hf.continuous).secondCountableTopology


end Flows.Framework.SectionGrid
end

open Set MeasureTheory Real
noncomputable section
namespace Flows.Framework.SectionGrid

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M}
    {d k : ℕ} {K₀ K κ e b δ L : ℝ}
    {A : Region S} {U : CoordinatesMap d S K₀}

/-- Circuit bound with the side of a cube.
The dimension enters through the diameter bound for the second cube. -/
theorem bound_displacement {s t : ℝ} {x x' y v : Axis d}
    (hk : 1 ≤ K) (hs : 0 ≤ s) (hb : 0 ≤ b) (he : 0 < e) (hle : b ≤ e)
    (hx : dist x x' ≤ K^2*s + 2*K*e^(1+κ)) (hy : dist y v ≤ d*b)
    (ht : |t + inner ℝ (x'-x) (v-y)| ≤ K*e^(2+κ)) :
    |t| ≤ (d*K^2+(2*d+1)*K)*(b*s+e^(2+κ)) := by
  have hp := zero_lt_one.trans_le hk
  have hi := abs_real_inner_le_norm (x'-x) (v-y)
  rw [← dist_eq_norm,← dist_eq_norm,dist_comm x',dist_comm v] at hi
  have hu := hi.trans (mul_le_mul hx hy dist_nonneg (by positivity))
  have hv : |t| ≤ K*e^(2+κ) + (K^2*s+2*K*e^(1+κ))*(d*b) := by
    simpa only [add_sub_cancel_right] using
      (abs_sub (t + inner ℝ (x'-x) (v-y)) _).trans (add_le_add ht hu)
  have hm : b*e^(1+κ) ≤ e^(2+κ) := by
    rw [show (2:ℝ)+κ = 1+κ+1 by ring,rpow_add_one he.ne',mul_comm]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have ha : 0 ≤ d*K^2*e^(2+κ) := by positivity
  have hc : 0 ≤ ((2:ℝ)*d+1)*K*b*s := by positivity
  linarith only [hv,mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ (d:ℝ)*K),ha,hc]


end Flows.Framework.SectionGrid
end
