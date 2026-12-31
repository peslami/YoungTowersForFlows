module

public import Flows.Anosov.RelativeMotion.RelativeOneFlight

/-! # Relative lengths of stable intervals -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {I J : Set ℝ} {a b y z D E : ℝ} {w u : ℝ → ℝ}

/-- Relative length.
Integrate the normalized derivative with the orientation of the interval. -/
def ell (w : ℝ → ℝ) (y z : ℝ) := ∫ v in y..z, w v

/-- Admissible density.
Control a continuous positive density between exponential bounds. -/
structure Weight (J : Set ℝ) (D : ℝ) (w : ℝ → ℝ) : Prop where
  interval : OrdConnected J
  continuous : ContinuousOn w J
  range : ∀ v ∈ J, w v ∈ Icc (exp (-D)) (exp D)

/-- Oriented length bounds.
Compare with ordinary length in increasing orientation. -/
theorem Weight.increasing (h : Weight J D w) (hy : y ∈ J) (hz : z ∈ J) (he : y ≤ z) :
    ell w y z ∈ Icc ((z-y)*exp (-D)) ((z-y)*exp D) := by
  have hc := (h.continuous.mono (h.interval.uIcc_subset hy hz)).intervalIntegrable (μ := volume)
  have hs := h.interval.out hy hz
  have h₁ := intervalIntegral.integral_mono_on he
    (intervalIntegrable_const (c := exp (-D))) hc (fun v hv => (h.range v (hs hv)).1)
  have h₂ := intervalIntegral.integral_mono_on he hc
    (intervalIntegrable_const (c := exp D)) (fun v hv => (h.range v (hs hv)).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- Strict positivity.
Use the lower bound on a nondegenerate interval. -/
theorem Weight.positive (h : Weight J D w) (hy : y ∈ J) (hz : z ∈ J) (he : y < z) :
    0 < ell w y z :=
  (mul_pos (sub_pos.mpr he) (exp_pos _)).trans_le (h.increasing hy hz he.le).1

/-- Absolute length bounds.
Include either orientation and degenerate intervals. -/
theorem Weight.absolute (h : Weight J D w) (hy : y ∈ J) (hz : z ∈ J) :
    |ell w y z| ∈ Icc (|z-y| * exp (-D)) (|z-y| * exp D) := by
  have aux (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) (he : a ≤ b) :
      |ell w a b| ∈ Icc (|b-a| * exp (-D)) (|b-a| * exp D) := by
    have hh := h.increasing ha hb he
    have h₀ := mul_nonneg (sub_nonneg.mpr he) (exp_pos (-D)).le
    rwa [abs_of_nonneg (h₀.trans hh.1),abs_of_nonneg (sub_nonneg.mpr he)]
  rcases le_total y z with he|he
  · exact aux _ _ hy hz he
  rw [ell,intervalIntegral.integral_symm,abs_neg,abs_sub_comm]
  exact aux _ _ hz hy he

/-- Difference of lengths.
Integrate the uniform difference of the two densities. -/
theorem ell_difference (ho : OrdConnected J) (hy : y ∈ J) (hz : z ∈ J)
    (hw : ContinuousOn w J) (hu : ContinuousOn u J) (h : ∀ v ∈ J, dist (w v) (u v) ≤ E) :
    dist (ell w y z) (ell u y z) ≤ E*|z-y| := by
  have hs := ho.uIcc_subset hy hz
  rw [Real.dist_eq,ell,ell,← intervalIntegral.integral_sub
    (hw.mono hs).intervalIntegrable (hu.mono hs).intervalIntegrable,← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro v hv
  rw [Real.norm_eq_abs,← Real.dist_eq]
  exact h v (hs (uIoc_subset_uIcc hv))

end Flows.Anosov.Relative
