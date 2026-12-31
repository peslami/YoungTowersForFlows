module

public import Flows.Framework.Recovery.SobolevCutoff

/-! # Splitting integrals with the height partition -/

@[expose] public section
open MeasureTheory Set Filter Real
namespace Flows.Framework.HeightPartition
noncomputable section
open scoped Topology ContDiff
variable {R s : ℝ}

/-- Weighted partition identity.
At every height the sum of the absolute contributions equals
the absolute value of the original integrand. -/
theorem abs_sum (hr : 0 ≤ R) (s x : ℝ) :
    HasSum (fun i => |piece R i s * x|) |x| := by
  have h := (sum_piece R s).mul_right |x|
  rw [one_mul] at h
  exact h.congr_fun fun i => by rw [abs_mul,abs_of_nonneg (range_piece hr i s).1]

/-- Splitting an integral.
The measured space may include the plaque coordinates together
with the height. The partition acts on the height alone. -/
theorem integral_pieces {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {F h : Z → ℝ} (hr : 0 ≤ R) (hf : Integrable F μ) (hm : Measurable h) :
    HasSum (fun i => ∫ z, piece R i (h z) * F z ∂μ) (∫ z, F z ∂μ) := by
  let G (i : ℕ) (z : Z) := piece R i (h z)*F z
  have he (z) : HasSum (fun i => |G i z|) |F z| := abs_sum hr (h z) (F z)
  refine hasSum_integral_of_dominated_convergence (F := G) (fun i z => |G i z|)
    (fun i => ((smooth R i).continuous.measurable.comp hm).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    (fun i => Eventually.of_forall fun z => (Real.norm_eq_abs _).le)
    (Eventually.of_forall fun z => (he z).summable) ?_ ?_
  · exact hf.abs.congr (Eventually.of_forall fun z => (he z).tsum_eq.symm)
  refine Eventually.of_forall fun z => ?_
  simpa only [one_mul] using (sum_piece R (h z)).mul_right (F z)

end
end Flows.Framework.HeightPartition
