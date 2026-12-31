import Flows.Billiards3D.Minimizers.WeightedBounds
import Flows.Billiards3D.Minimizers.TransverseDisplacement

/-! # Localization of the transverse comparison to a single incidence block -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table}

private theorem scale_in_block {s : ℝ} (hs : 0 < s) {i j : ℤ} {K : ℕ}
    (h₁ : i - K ≤ j) (h₂ : j ≤ i + K) :
    scale s j ≤ exp (s*K) * scale s i := by
  unfold scale
  rw [← exp_add, exp_le_exp]
  have h : |(i:ℝ) - j| ≤ (K:ℝ) := by
    rw [abs_le]
    exact_mod_cast (show -(K:ℤ) ≤ i-j ∧ i-j ≤ K by omega)
  have hi : |(i:ℝ)| ≤ (K:ℝ) + |(j:ℝ)| := by
    have hm := abs_add_le ((i:ℝ) - j) (j:ℝ)
    rw [sub_add_cancel] at hm
    exact hm.trans (add_le_add_left h _)
  linarith only [mul_le_mul_of_nonneg_left hi hs.le]

/-- Pre-physicality bounds for each leg and its two vertices. The constant
depends only on the table control, with a common rate for both halves. -/
theorem decay (d : Control T) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (w : Orbit T) (x : Positions) (l r i : ℤ) (t : ℝ),
      0 ≤ t → Weighted w x l r (speedRate d) t → i ∈ Ico l r →
      (∃ v : ℝ, ‖a w x i - v • w.v i‖ ≤ A*t*scale (speedRate d) i) ∧
      ‖b w x i‖ ≤ A*t*scale (speedRate d) i ∧
      w.cosine i * ‖a w x i‖^2 ≤ (A*t*scale (speedRate d) i)^2 ∧
      w.cosine (i+1) * ‖a w x (i+1)‖^2 ≤ (A*t*scale (speedRate d) i)^2 := by
  obtain ⟨C, _, hC⟩ := projected_bound d
  let s := speedRate d
  have hs : 0 < s := speedRate_pos d
  let G := exp (s*d.K)
  have hG : 1 ≤ G := one_le_exp_iff.mpr (by positivity)
  let A := max 1 C * G
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hG
  refine ⟨A,hA,?_⟩
  intro w x l r i t ht h hi
  obtain ⟨hil,hir⟩ := hi
  have hk := d.one
  let p := max l (i - d.K)
  let D := G*t*scale s i
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (zero_le_one.trans hG) ht) (scale_pos s _).le
  have hsub (j : ℤ) (hj : j ∈ Icc p (i+1)) : j ∈ Icc l r := by
    simp only [mem_Icc,p] at *
    omega
  have hscale (j : ℤ) (hj : j ∈ Icc p (i+1)) : t * scale s j ≤ D := by
    have hd := scale_in_block (K := d.K) (i := i) (j := j) hs
      (by simp only [mem_Icc,p] at hj; omega) (by have := hj.2; omega)
    exact (mul_le_mul_of_nonneg_left hd ht).trans_eq (by unfold D G; ring)
  have hpos (j : ℤ) (hj : j ∈ Icc p (i+1)) :
      w.cosine j * ‖a w x j‖^2 ≤ D^2 :=
    (h.pos _ (hsub j hj)).trans
      (pow_le_pow_left₀ (mul_nonneg ht (scale_pos s _).le) (hscale j hj) 2)
  have hv (j : ℤ) (hj : j ∈ Ico p (i+1)) : ‖b w x j‖ ≤ D := by
    have hj' : j ∈ Icc p (i+1) := ⟨hj.1,hj.2.le⟩
    exact (h.vel j ⟨(hsub j hj').1,by have := hj.2; omega⟩).trans (hscale j hj')
  have hp : p ≤ i := by unfold p; omega
  obtain ⟨v,hv'⟩ := hC w x p (i+1) i D hD hp (by omega)
    (fun j hj => h.near j (hsub j hj)) hv hpos (by
      by_cases hlt : p + (d.K : ℤ) ≤ i+1
      · exact Or.inl hlt
      have he : p = l := by unfold p at *; omega
      right; left
      exact le_trans (by rw [he]; exact h.first) (hscale p ⟨le_rfl, by omega⟩))
  have hdiff : D ≤ A*t*scale s i := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans hG) (le_max_left (1:ℝ) C)) ht) (scale_pos s i).le
  refine ⟨⟨v,hv'.trans ?_⟩,(hv i ⟨hp,by omega⟩).trans hdiff,
    (hpos i ⟨hp,by omega⟩).trans (pow_le_pow_left₀ hD hdiff 2),
    (hpos _ ⟨by omega,le_rfl⟩).trans (pow_le_pow_left₀ hD hdiff 2)⟩
  exact (mul_le_mul_of_nonneg_right (le_max_right 1 C) hD).trans_eq (by unfold A D; ring)

end Flows.Billiards3D.Section.Polygon
