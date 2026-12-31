module

public import Flows.Anosov.Scales.ScalesCrossingSlice
public import Flows.Anosov.Scales.ScalesBand
public import Flows.Anosov.RelativeMotion.RelativeTestLimit

/-! # Detecting a circuit on one of two intervals -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {n m : ℕ} {l l' x y C : ℝ}
    {Q : Band P n l}

/-- One large value.
Use positive lower bounds for both relative lengths. -/
theorem one_interval {z t p q : ℝ} (hz : z < t) (hp : p < q) (hC : 0 < C) (D : ℝ) :
    ∃ c > 0, ∀ {J : Set ℝ} {w : ℝ → ℝ}, Weight J D w →
      z ∈ J → t ∈ J → p ∈ J → q ∈ J →
      ∀ (U : ℝ → ℝ → ℝ) (b : ℝ), 0 ≤ b → C*b ≤ |test w U z t p q| →
      c*b ≤ |U z t| ∨ c*b ≤ |U p q| := by
  let d := min (t-z) (q-p) * exp (-D)
  have hd : 0 < d := mul_pos (lt_min (sub_pos.mpr hz) (sub_pos.mpr hp)) (exp_pos _)
  refine ⟨C*d/2,by positivity,?_⟩
  intro J w hw hz' ht' hp' hq' U b hb h
  have aux (a e : ℝ) (ha : a ∈ J) (he : e ∈ J) (hl : a < e)
      (hi : min (t-z) (q-p) ≤ e-a) (hs : |U a e| < C*d/2*b) :
      |U a e / ell w a e| < C*b/2 := by
    have h₁ := hw.positive ha he hl
    have h₂ : d ≤ ell w a e := (mul_le_mul_of_nonneg_right hi
      (exp_pos (-D)).le).trans (hw.increasing ha he hl.le).1
    rw [abs_div, abs_of_pos h₁, div_lt_iff₀ h₁]
    exact hs.trans_le ((show C*d/2*b = C*b/2*d by ring).le.trans
      (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  by_contra! hh
  have h₃ := aux z t hz' ht' hz (min_le_left _ _) hh.1
  have h₄ := aux p q hp' hq' hp (min_le_right _ _) hh.2
  exact (h.trans (abs_sub _ _)).not_gt (by linarith)

/-- Test on a band.
Use the common logarithmic distortion bound. -/
theorem Band.test_lower (P : Parameters A) {z t p q : ℝ}
    (hz : z < t) (hp : p < q) (hC : 0 < C) :
    ∃ c > 0, ∀ n (Q : Band P n l), ∀ y ∈ Icc Q.c Q.d,
      z ∈ Icc Q.c Q.d → t ∈ Icc Q.c Q.d → p ∈ Icc Q.c Q.d → q ∈ Icc Q.c Q.d →
      let U := (A.coefficients Q.U.b).time Q.a Q.b
      C*(Q.b-Q.a) ≤ |test (rho Q.S.g n y) U z t p q| →
      c*(Q.b-Q.a) ≤ |U z t| ∨ c*(Q.b-Q.a) ≤ |U p q| := by
  obtain ⟨c,hc,h⟩ := one_interval hz hp hC P.D
  refine ⟨c,hc,?_⟩
  intro n Q y hy h₁ h₂ h₃ h₄
  exact h (Q.weight hy) h₁ h₂ h₃ h₄ _ _ (sub_nonneg.mpr Q.hor.le)

end Flows.Anosov.Scales
