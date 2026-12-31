module

public import Flows.Framework.Cancellation.BlockPower

/-! # Choice of the height interval after block contraction -/

@[expose] public section
namespace Flows.Framework.YoungStructure.Realization
noncomputable section

/-- Balance of the two width terms.
Choose the interval length `b` so that the width term gains the
factor `r^(δ/2)`. Since `η < 1`, the mean over this interval
gains at least the same factor. -/
theorem width_balance {δ η r H K A : ℝ} (hδ : 0 < δ) (hδη : δ < η) (hη : η < 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hH : 0 ≤ H) (hK : 0 ≤ K) (hA : A ≤ K*r^(-η+δ)) :
    let b := r^(1-δ/(2*η))
    0 < b ∧ b ≤ 1 ∧ 2*(H*(2*r)/b + b^η*A) ≤ 2*(2*H+K)*r^(δ/2) := by
  intro b
  have he := hδ.trans hδη
  have hu : δ/(2*η) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hl : δ/2 ≤ δ/(2*η) :=
    div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
  have hp : 0 < b := Real.rpow_pos_of_pos hr _
  refine ⟨hp,Real.rpow_le_one hr.le hr' (sub_nonneg.mpr hu),?_⟩
  have hm : H*(2*r)/b ≤ 2*H*r^(δ/2) := by
    calc
      _ = 2*H*r^(δ/(2*η)) := by
        rw [div_eq_iff hp.ne']
        unfold b
        rw [mul_assoc,← Real.rpow_add hr,add_sub_cancel,Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr hr' hl) (by positivity)
  have hw : b^η*A ≤ K*r^(δ/2) := by
    calc
      _ = A*b^η := mul_comm _ _
      _ ≤ K*r^(-η+δ)*b^η := mul_le_mul hA le_rfl (by positivity) (by positivity)
      _ = K*r^(δ/2) := by
        unfold b
        rw [← Real.rpow_mul hr.le,mul_assoc,← Real.rpow_add hr]
        congr 2
        field_simp
        ring
  linarith only [hm,hw]

end
end Flows.Framework.YoungStructure.Realization
