import Flows.Billiards3D.Minimizers.WeightedBounds

/-! # A common cosine floor for both endpoints of every protected flight -/

open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table}

/-- Both squared margins imply one lower bound at the collision index.
A single exponential step accounts for the change of index at the final endpoint. -/
theorem incidence_floor (d : Control T) {k α : ℝ} (hk : 0 < k) (ha : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ (i j : ℤ) (r a b : ℝ),
      (j = i ∨ j = i+1) → 0 < r → r ≤ d.R → 0 < a → 0 < b →
      k*scale α i ≤ r^2*a^2 → k*scale α i/(4*exp α) ≤ r^2*b^2 →
      c*scale (α/2) j ≤ min a b := by
  have hR := d.radius_pos
  let L := k / (4 * exp α) / d.R^2
  have hL : 0 < L := by unfold L; positivity
  refine ⟨√L / exp (α/2),by positivity,?_⟩
  intro i j r a b hij hr hr' ha' hb' hm hn
  have hs := scale_pos (α/2) i
  have hscale : scale (α/2) j ≤ exp (α/2) * scale (α/2) i := by
    rcases hij with rfl|rfl
    · exact le_mul_of_one_le_left hs.le (one_le_exp_iff.mpr (half_pos ha).le)
    exact scale_prev (half_pos ha).le i
  have hshift : √L / exp (α/2) * scale (α/2) j ≤ √L * scale (α/2) i := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (exp_pos _), mul_assoc, mul_comm (scale _ _)]
    exact mul_le_mul_of_nonneg_left hscale (sqrt_nonneg _)
  have hsq : scale (α/2) i ^ 2 = scale α i := by
    rw [scale,scale,sq,← exp_add]
    congr 1
    ring
  have aux (x : ℝ) (hx : 0 < x) (h : k*scale α i/(4*exp α) ≤ r^2*x^2) :
      √L * scale (α/2) i ≤ x := by
    apply (sq_le_sq₀ (by positivity) hx.le).mp
    rw [mul_pow,sq_sqrt hL.le,hsq]
    apply le_of_mul_le_mul_left _ (pow_pos hR 2)
    calc
      _ = k * scale α i / (4 * exp α) := by unfold L; field_simp
      _ ≤ _ := h.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hr.le hr' 2) (sq_nonneg _))
  have h₁ : 1 ≤ exp α := one_le_exp_iff.mpr ha.le
  have h₂ : k * scale α i / (4*exp α) ≤ k * scale α i :=
    div_le_self (mul_pos hk (scale_pos _ _)).le (by linarith only [h₁])
  exact hshift.trans (le_min (aux a ha' (h₂.trans hm)) (aux b hb' hn))

end Flows.Billiards3D.Section.Polygon
end
