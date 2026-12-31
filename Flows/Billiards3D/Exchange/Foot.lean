import Billiard3D.Setting.SingularMeasure
import Billiard3D.Coupling.Fronts

/-! # Foot -/

open Billiard3D Billiard3D.Table Set
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}

namespace Cutoff

/-- A segment that approaches a third sphere has its
perpendicular foot strictly between the shifted section and its far end. -/
theorem foot_inside {r a u b L t s : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hs : s ≤ a) (ht : t ∈ Icc 0 L)
    (h₀ : (r+4*a)^2 ≤ b + u^2)
    (hL : (r+4*a)^2 ≤ b + (L-u)^2)
    (h : b + (t-u)^2 < (r+s)^2) (hs' : 0 < s) :
    a < u ∧ u < L := by
  have h' : b + (t-u)^2 < (r+a)^2 := h.trans_le (pow_le_pow_left₀ (by positivity)
    (by linarith) _)
  have big : (r+a)^2 + a^2 < (r+4*a)^2 := by nlinarith [mul_pos hr ha]
  constructor
  · by_contra! he
    by_cases hu : u ≤ 0
    · have : u^2 ≤ (t-u)^2 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 hu]
      linarith [sq_nonneg a]
    have : u^2 ≤ a^2 := pow_le_pow_left₀ (by linarith) he _
    linarith [sq_nonneg (t-u)]
  · by_contra! he
    have : (L-u)^2 ≤ (t-u)^2 := by
      rw [← neg_sq (L-u),← neg_sq (t-u)]
      exact pow_le_pow_left₀ (by linarith) (by linarith [ht.2]) _
    linarith [sq_nonneg a]

/-- The squared distance to a centre along a unit flight. -/
theorem line_sq {y : E3 × E3} (hy : ‖y.2‖ = 1) (o : E3) (r t : ℝ) :
    ‖(flow0 t y).1 - o‖^2 = tanH o r y + r^2 + (t - (-tanS o y))^2 := by
  have ht : ‖(flow0 t y).2‖ = 1 := hy
  have he := tanH_eq (c := o) (r := r) ht
  rw [tanH_flow0 hy, tanS_flow0 hy] at he
  linarith

/-- Upper and lower bounds on the squared impact parameter
follow by evaluating at the near point and at the perpendicular foot. -/
theorem close_line {y : E3 × E3} (hy : y ∈ T.Omega) {i : Fin T.k} {z : Fin 3 → ℤ}
    {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (hs' : s ≤ a) (hs₁ : s ≤ 1)
    (h₀ : T.radius i + 4*a ≤ ‖y.1 - T.ctr i z‖)
    (hL : T.radius i + 4*a ≤ ‖(flow0 (T.tau1 y) y).1 - T.ctr i z‖)
    (ht : t ∈ Icc 0 (T.tau1 y)) (h : ‖(flow0 t y).1 - T.ctr i z‖ < T.radius i + s) :
    a < -tanS (T.ctr i z) y ∧ -tanS (T.ctr i z) y < T.tau1 y ∧
    |tanH (T.ctr i z) (T.radius i) y| ≤ (2*T.radius i + 1) * s := by
  have hr := T.radius_pos i
  have hi := line_sq hy.2.1 (T.ctr i z) (T.radius i)
  have h1 := pow_le_pow_left₀ (by positivity) h₀ 2
  have h2 := pow_le_pow_left₀ (by positivity) hL 2
  have h3 := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [hi] at h2 h3
  have h0 := hi 0
  simp only [flow0,zero_smul,add_zero,zero_sub,neg_neg] at h0
  rw [h0, ← neg_sq (tanS _ _)] at h1
  obtain ⟨hu,hu'⟩ := foot_inside hr ha hs' ht h1 h2 h3 hs
  have hm := flow0_mem_Omega hy (ha.trans hu).le (fun hh => hu'.not_ge hh.2)
  have h4 := pow_le_pow_left₀ hr.le (mem_config_iff.mp hm.1 i z) 2
  rw [hi,sub_self] at h4
  refine ⟨hu,hu',?_⟩
  rw [abs_of_nonneg (by linarith : 0 ≤ tanH (T.ctr i z) (T.radius i) y)]
  nlinarith [sq_nonneg (t - (-tanS (T.ctr i z) y)),mul_le_mul_of_nonneg_left hs₁ hs.le]

end Cutoff
end Flows.Billiards3D.Section
