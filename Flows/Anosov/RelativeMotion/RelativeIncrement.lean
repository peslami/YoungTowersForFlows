module

public import Flows.Anosov.RelativeMotion.RelativeBounds

/-! # Differences of successive relative derivatives -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Relative
open Passage
variable {g : ℕ → ℝ → ℝ} {J : Set ℝ} {i n : ℕ} {y z m H η ν R : ℝ}

/-- One additional step.
Multiply the old ratio by the ratio for the final coordinate change. -/
theorem next (h : Regular g J n m H η) (hi : i < n) (hy : y ∈ J) (hz : z ∈ J) :
    rho g (i+1) y z =
      (deriv (g i) (coord g i z) / deriv (g i) (coord g i y)) * rho g i y z := by
  rw [rho,coord,deriv_comp z (h.diff i hi z hz) (h.derivative hi.le hz).1,
    deriv_comp y (h.diff i hi y hy) (h.derivative hi.le hy).1,rho,div_mul_div_comm]

/-- Increment constant.
Combine the distortion bound with the lower derivative bound. -/
def incrementBound (m H η ν R : ℝ) :=
  m⁻¹ * H * R ^ η * exp (distortionBound m H η ν R)

/-- Geometric increment bound.
Use contraction of the stable coordinate and the variation of a single derivative. -/
theorem increment (h : Regular g J n m H η) (ho : OrdConnected J)
    (hν : 0 < ν) (hR : 0 ≤ R)
    (hi : i < n) (hy : y ∈ J) (hz : z ∈ J)
    (hlen : ∀ j < n, dist (coord g j z) (coord g j y) ≤ R * exp (-ν*j)) :
    dist (rho g i y z) (rho g (i+1) y z) ≤
      incrementBound m H η ν R * exp (-ν*η)^i := by
  have hm := h.positive
  have hH := h.bound
  have he := h.exponent
  have hu := h.lower i hi y hy
  have hn := abs_pos.mp (hm.trans_le hu)
  have hd := (h.variation i hi z hz y hy).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg (hlen i hi) he.le) hH)
  rw [Real.mul_rpow hR (exp_pos _).le,← Real.exp_mul,show -ν*(i:ℝ)*η = i*(-ν*η)
    by ring,exp_nat_mul] at hd
  have hb := (bounds h ho hν hR hi.le hy hz hlen).2
  rw [dist_comm,Real.dist_eq,next h hi hy hz,← sub_one_mul,
    div_sub_one hn,abs_mul,abs_div,abs_of_pos (positive h ho hi.le hy hz)]
  refine (mul_le_mul (div_le_div₀ (by positivity) hd hm hu) hb
    (positive h ho hi.le hy hz).le (by positivity)).trans_eq ?_
  unfold incrementBound
  ring

end Flows.Anosov.Relative
