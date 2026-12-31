import Flows.Billiards3D.Tiles.Coordinate

/-! # Comparing section distances across a product -/

open Billiard3D Set Real
noncomputable section
namespace Flows.Billiards3D.Section
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K₀ K E : ℝ}

/-- Separation in the first coordinate plane.
At a fixed past both product coordinates have the same second component. -/
theorem Local.horizontal (f : Local K₀) (U : Chart S K₀) (hk : 1 ≤ K₀)
    (hK : K₀ ≤ K)
    {p q : M} (hp : p ∈ U.domain ∩ surface S) (hq : q ∈ U.domain ∩ surface S)
    {x x' y : Plane}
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

/-- Upper bound for the section circuit.
All four corners use the same affine coordinates on the product. -/
theorem circuit_bound_of_horizontal {d b κ e t : ℝ} {x x' y v : Plane}
    (hk : 1 ≤ K) (hd : 0 ≤ d) (hb : 0 ≤ b) (he : 0 < e) (hle : b ≤ e)
    (hx : dist x x' ≤ K^2*d + 2*K*e^(1+κ)) (hy : dist y v ≤ 2*b)
    (ht : |t + inner ℝ (x'-x) (v-y)| ≤ K*e^(2+κ)) :
    |t| ≤ (2*K^2+5*K)*(b*d+e^(2+κ)) := by
  have hp := zero_lt_one.trans_le hk
  have hi := abs_real_inner_le_norm (x'-x) (v-y)
  rw [← dist_eq_norm,← dist_eq_norm,dist_comm x',dist_comm v] at hi
  have hu := hi.trans (mul_le_mul hx hy dist_nonneg (by positivity))
  have hv : |t| ≤ K*e^(2+κ) + (K^2*d+2*K*e^(1+κ))*(2*b) := by
    simpa only [add_sub_cancel_right] using
      (abs_sub (t + inner ℝ (x'-x) (v-y)) _).trans (add_le_add ht hu)
  have hm : b*e^(1+κ) ≤ e^(2+κ) := by
    rw [show (2:ℝ)+κ = 1+κ+1 by ring,rpow_add_one he.ne',mul_comm]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have ha : 0 ≤ 2*K^2*e^(2+κ) := by positivity
  have hc : 0 ≤ 5*K*b*d := by positivity
  linarith only [hv,mul_le_mul_of_nonneg_left hm hp.le,ha,hc]

end Flows.Billiards3D.Section
