module

public import Flows.Anosov.RelativeMotion.RelativeProjection

/-! # Power bounds for projected functions -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Relative
variable {a b y z D E η : ℝ} {w : ℝ → ℝ} {U : ℝ → ℝ → ℝ}

/-- Power bound on intervals.
Control all oriented intervals by a power of their length. -/
def PowerBound (J : Set ℝ) (η E : ℝ) (U : ℝ → ℝ → ℝ) :=
  ∀ y ∈ J, ∀ z ∈ J, |U y z| ≤ E * |z-y| ^ η

/-- Bound on the normalizing fraction.
Convert a global power bound to a local one. -/
theorem Weight.fraction (h : Weight (Icc a b) D w) (hab : a < b)
    (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) (hη : 0 < η) (hη' : η ≤ 1) :
    |ell w y z / ell w a b| * |b-a|^η ≤ exp D/exp (-D) * |z-y|^η := by
  have h₁ := (h.absolute hy hz).2
  have h₂ := (h.increasing (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le).1
  have hp := sub_pos.mpr hab
  have hl : |z-y| ≤ b-a := abs_le.mpr ⟨by linarith [hy.2,hz.1],by linarith [hy.1,hz.2]⟩
  rw [abs_div,abs_of_pos ((mul_pos hp (exp_pos _)).trans_le h₂),abs_of_pos hp]
  calc _ ≤ (|z-y| * exp D / ((b-a)*exp (-D))) * (b-a)^η :=
         mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) h₁ (by positivity) h₂)
           (by positivity)
       _ = exp D/exp (-D) * (|z-y| * (b-a)^η / (b-a)) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left
         ((div_le_iff₀ hp).mpr (length_power (abs_nonneg _) hp hl hη hη')) (by positivity)

/-- Projection estimate.
Keep the same exponent after subtracting the relative length component. -/
theorem PowerBound.projected (h : PowerBound (Icc a b) η E U)
    (hw : Weight (Icc a b) D w) (hab : a < b)
    (hη : 0 < η) (hη' : η ≤ 1) (hE : 0 ≤ E) :
    PowerBound (Icc a b) η ((1+exp D/exp (-D))*E) (project w a b U) := by
  intro y hy z hz
  have hu := h a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le)
  have hp := hw.fraction hab hy hz hη hη'
  unfold project
  refine (abs_sub _ _).trans (add_le_add (d := E * (exp D/exp (-D) * |z-y|^η)) (h y hy z hz) ?_ |>.trans_eq ?_)
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans
      ((show |ell w y z / ell w a b| * (E * |b-a|^η) = E *
        (|ell w y z / ell w a b| * |b-a|^η) by ring).trans_le
        (mul_le_mul_of_nonneg_left hp hE))
  ring

end Flows.Anosov.Relative
