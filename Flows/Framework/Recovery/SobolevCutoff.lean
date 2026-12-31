module

public import Flows.Framework.Recovery.SobolevMultiplier

/-! # Uniform Sobolev estimates for the partition pieces -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open scoped ContDiff
namespace SobolevLine

/-- Sobolev cutoff.
The product rule bounds the derivative by the original derivative
and a multiple of the original function. The height norm cannot
increase when the cutoff has absolute value at most one. -/
theorem cutoff (h : SobolevLine f) (hg : ContDiff ℝ ∞ g) (hk : 0 ≤ K)
    (hu : ∀ s, |g s| ≤ 1) (hd : ∀ s, |deriv g s| ≤ K) :
    ∃ w : SobolevLine (g*f), w.value = g*h.value ∧
      ‖w.finite.toLp (g*f)‖ ≤ ‖h.finite.toLp f‖ ∧ w.normH1 ≤ (K+2)*h.normH1 := by
  obtain ⟨hf,h₁⟩ := bounded_mul h.finite hg.continuous.measurable zero_le_one hu
  obtain ⟨ha,h₂⟩ := bounded_mul h.finite (measurable_deriv _) hk hd
  obtain ⟨hb,h₃⟩ := bounded_mul h.gradient hg.continuous.measurable zero_le_one hu
  have he : deriv (g*h.value) =ᵐ[volume] deriv g*f + g*deriv h.value := h.product_deriv hg
  have hm : MemLp (deriv (g*h.value)) 2 volume := (memLp_congr_ae he).mpr (ha.add hb)
  let w : SobolevLine (g*f) := {
    value := g*h.value
    agrees := h.agrees.mono fun s hs => congrArg (g s * ·) hs
    local_ac := fun a b =>
      ((hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval).mul
        (h.local_ac a b)
    finite := hf
    gradient := hm }
  have hv : ‖hf.toLp (g*f)‖ ≤ ‖h.finite.toLp f‖ := by
    simpa only [heightSize_eq hf,one_mul] using h₁.size
  have hj : ‖hm.toLp _‖ ≤ K*‖h.finite.toLp f‖ + ‖h.gradient.toLp _‖ := by
    rw [hm.toLp_congr (ha.add hb) he,ha.toLp_add hb]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [heightSize_eq ha] using h₂.size
    · simpa only [heightSize_eq hb,one_mul] using h₃.size
  refine ⟨w,rfl,hv,?_⟩
  have hx := h.components
  change Real.sqrt (‖hf.toLp _‖^2 + ‖hm.toLp _‖^2) ≤ _
  refine le_trans (b := ‖hf.toLp _‖ + ‖hm.toLp _‖) ?_ ?_
  · exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [mul_nonneg (norm_nonneg (hf.toLp _)) (norm_nonneg (hm.toLp _))]⟩
  linarith [hx.1,hx.2,mul_le_mul_of_nonneg_left hx.1 hk]

/-- Uniform Sobolev bound for the partition.
Fix the constant before choosing the radius, index or height
function. The representative on each piece is the cutoff times
the given representative. -/
theorem partition_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R → ∀ (i : ℕ) (f : ℝ → ℝ) (h : SobolevLine f),
      ∃ w : SobolevLine (HeightPartition.piece R i*f),
        w.value = HeightPartition.piece R i*h.value ∧
        ‖w.finite.toLp _‖ ≤ ‖h.finite.toLp f‖ ∧ w.normH1 ≤ C*h.normH1 := by
  obtain ⟨B,hB,hd⟩ := HeightPartition.derivative_bound
  refine ⟨B+2,by positivity,fun R hr i f h =>
    h.cutoff (HeightPartition.smooth R i) hB.le (fun s => ?_) (hd R i)⟩
  obtain ⟨hl,hu⟩ := HeightPartition.range_piece hr i s
  rwa [abs_of_nonneg hl]

end SobolevLine
end
end Flows.Framework
