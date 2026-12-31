module

public import Flows.Anosov.Geometry.Base

/-! # Strict bounds for the graph transform -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace Flows.Anosov.Flow.Normal

/-- Contraction margins.
Allow for chart distortion before enlarging the derivative bounds. -/
theorem margin {η L N D : ℝ} (_he : 0 < η) (he' : η ≤ 1)
    (hN : 1 ≤ N) (hD : 0 ≤ D) (hL : 0 ≤ L) (hl : L < 1/4)
    (hk : Contracts η ((2*N)^2*L) D) :
    ∃ a c : ℝ, 1 ≤ a ∧ N*D < a ∧ L < c ∧ c*a ≤ 1/4 ∧ c*a*a^η ≤ 1/2 := by
  let a := max 1 (2*N*D)
  have ha : 1 ≤ a := le_max_left _ _
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hn : 1 ≤ 2*N := by linarith
  have hn' : 0 ≤ 2*N := zero_le_one.trans hn
  have h₀ : N*D < a := by
    linarith [show 2*N*D ≤ a from le_max_right _ _]
  have h : L*a < 1/4 ∧ L*a*a^η < 1/2 := by
    rcases le_total (2*N*D) 1 with h₁|h₁
    · simp only [a,max_eq_left h₁,Real.one_rpow,mul_one]
      exact ⟨hl,hl.trans (by norm_num)⟩
    · unfold a
      rw [max_eq_right h₁]
      constructor
      · apply lt_of_le_of_lt _ hk.1
        calc
          _ = 2*N*(L*D) := by ring
          _ ≤ (2*N)^2*(L*D) := mul_le_mul_of_nonneg_right (by nlinarith)
            (mul_nonneg hL hD)
          _ = _ := by ring
      · apply lt_of_le_of_lt _ (hk.2.trans (show (1:ℝ)/4 < 1/2 by norm_num))
        calc
          _ = (2*N)^η * (2*N*L*D*D^η) := by rw [Real.mul_rpow hn' hD]; ring
          _ ≤ (2*N) * (2*N*L*D*D^η) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_self_of_one_le hn he') (by positivity)
          _ = _ := by ring
  let c := min (1/4 / a) (1/2 / (a*a^η))
  have haη : 0 < a*a^η := by positivity
  refine ⟨a,c,ha,h₀,lt_min ((lt_div_iff₀ ha').mpr h.1)
    ((lt_div_iff₀ haη).mpr (by rw [← mul_assoc]; exact h.2)),
    (le_div_iff₀ ha').mp (min_le_left _ _),?_⟩
  rw [mul_assoc]
  exact (le_div_iff₀ haη).mp (min_le_right _ _)

end Flows.Anosov.Flow.Normal
