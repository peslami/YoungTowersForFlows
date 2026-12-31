module

public import Flows.Framework.Recovery.HeightPartition
public import Flows.Framework.Profiles.SobolevInputs

/-! # Multiplication of Sobolev representatives by smooth cutoffs -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open scoped ContDiff
namespace SobolevLine

/-- Differentiability on the line.
Use the local absolute continuity on a countable exhaustion
to get one full set of heights. -/
theorem differentiable_ae (h : SobolevLine f) :
    ∀ᵐ s ∂volume, DifferentiableAt ℝ h.value s := by
  have he := ae_all_iff.mpr (fun n : ℕ => (h.local_ac (-n) n).ae_differentiableAt)
  filter_upwards [he] with s hs
  obtain ⟨n,hn⟩ := exists_nat_gt |s|
  exact hs n (mem_uIcc.mpr (Or.inl (abs_le.mp hn.le)))

/-- Derivative of a product.
Use the given representative of the input on the common full
set where it equals the absolutely continuous representative. -/
theorem product_deriv (h : SobolevLine f) (hg : ContDiff ℝ ∞ g) :
    deriv (g * h.value) =ᵐ[volume] fun s => deriv g s * f s + g s * deriv h.value s := by
  filter_upwards [h.differentiable_ae,h.agrees] with s hs he
  rw [deriv_mul (hg.differentiable (by simp) s) hs,he]

/-- Bounded multiplier in square integral.
A uniform absolute bound multiplies the height norm by at most
the same factor. -/
theorem bounded_mul (hf : MemLp f 2 volume) (hg : Measurable g)
    (hk : 0 ≤ K) (hb : ∀ s, |g s| ≤ K) :
    MemLp (g*f) 2 volume ∧ HeightBound (g*f) (K * ‖hf.toLp f‖) := by
  have he : MemLp (g*f) 2 volume := hf.of_le_mul
    (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable) (c := K)
    (Eventually.of_forall fun s => by
      simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hb s) (abs_nonneg _))
  have hu := height_of_memLp hf
  have hK := hu.scale (a := K) (L := K * ‖hf.toLp f‖) (by rw [abs_of_nonneg hk])
  refine ⟨he,by positivity,he.integrable_sq,le_trans (integral_mono he.integrable_sq hK.2.1 ?_) hK.2.2⟩
  intro s
  simp only [Pi.mul_apply,mul_pow]
  have hsq : g s ^ 2 ≤ K^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb s) _
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

end SobolevLine
end
end Flows.Framework
