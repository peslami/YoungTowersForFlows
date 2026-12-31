import Flows.Billiards3D.Transport.WeakDirection
import Flows.Billiards3D.Transport.TransportWeights
import Flows.Billiards3D.Transport.PartsProducts

/-! # Summation of the derivatives over the preceding collisions -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard

/-- Product estimate in the last width.
The inverse charts supply a geometric factor for each earlier index.
Only monotonicity of the widths is used in the summation. -/
theorem past_bound {f : ℕ → E2 → ℝ} {x : E2} {k : ℕ} {r C : ℝ} {σ : ℕ → ℝ}
    (hr : r ∈ Ico (0:ℝ) 1) (hc : 0 ≤ C) (hs : Antitone σ) (hp : 0 < σ k)
    (hf : ∀ i ≤ k, DifferentiableAt ℝ (f i) x ∧
      ‖f i x‖ ≤ 1 ∧ ‖fderiv ℝ (f i) x‖ ≤ C*r^(k-i)/σ i) :
    let g := fun y => ∏ i ∈ Finset.range (k+1), f i y
    DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ C*(1-r)⁻¹*(σ k)⁻¹ := by
  have hr' := hr.1
  have he : (fun y => ∏ i ∈ Finset.range (k+1), f i y) = Chart.pastCut f (k+1) := by
    ext y
    simp [Chart.pastCut]
  intro g
  unfold g
  rw [he]
  obtain ⟨hd,_,hb⟩ := Chart.cutoff_product (k := k+1)
    (fun i hi => (hf i (Nat.le_of_lt_succ hi)).1)
    (fun i hi => (hf i (Nat.le_of_lt_succ hi)).2.1)
  refine ⟨hd,hb.trans ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), C*r^(k-i)/σ k := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact (hf i h).2.2.trans (div_le_div_of_nonneg_left (by positivity) hp (hs h))
    _ = C*(∑ i ∈ Finset.range (k+1), r^i)*(σ k)⁻¹ := by
      rw [← Finset.sum_div,← Finset.mul_sum,div_eq_mul_inv,
        ← Finset.sum_range_reflect (fun i => r^i) (k+1)]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (geometric hr _) hc) (inv_nonneg.mpr hp.le)

end Flows.Billiards3D.Front.Rotation.Transport.Disk
