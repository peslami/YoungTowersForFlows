module

public import Flows.Framework.Replacement.ProfileNets
public import Flows.Framework.Recovery.WeightedIntegral

/-! # Finite approximations of exponentially decreasing profiles

Use the same exponential bound at every future and throughout
the family. This supplies a square integrable majorant on the
whole height axis before any delay is chosen. -/

@[expose] public section
open MeasureTheory Set Filter Function Topology
noncomputable section
namespace Flows.Framework.TimeMeans
variable {X I : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {B c γ : ℝ}

/-- Square integrable majorant.
The constant factor is integrated in the future and the
inverse weight in height against Lebesgue measure. -/
theorem output_majorant (hc : 0 < c) (B : ℝ) :
    Integrable (fun p : X × ℝ => (B * Real.exp (-c * |p.2|))^2) (ν.prod volume) := by
  have hi := (integrable_const (μ := ν) (B^2)).mul_prod (WeightedHeight.inverse_square hc)
  simpa only [mul_pow,neg_mul] using hi

/-- Uniform second norm.
Only the decay exponent and the finite base measure enter
the constant multiplying the size of the profile. -/
theorem output_lp (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : X → ℝ → ℝ) (B : ℝ), 0 ≤ B →
      Measurable (uncurry v) → (∀ x s, |v x s| ≤ B * Real.exp (-c * |s|)) →
      MemLp (uncurry v) 2 (ν.prod volume) ∧ lpNorm (uncurry v) 2 (ν.prod volume) ≤ C*B := by
  let g := fun p : X × ℝ => Real.exp (-c * |p.2|)
  refine ⟨lpNorm g 2 (ν.prod volume),lpNorm_nonneg,?_⟩
  intro v B hB hm hb
  have hu : Measurable (B • g) := by
    change Measurable fun p : X × ℝ => B * Real.exp (-c * |p.2|)
    fun_prop
  have hi : MemLp (B • g) 2 (ν.prod volume) :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr (output_majorant ν hc B)
  have hle (p : X × ℝ) : ‖uncurry v p‖ ≤ (B • g) p :=
    (Real.norm_eq_abs _).le.trans (hb p.1 p.2)
  refine ⟨hi.mono' hm.aestronglyMeasurable (ae_of_all _ hle),
    (lpNorm_mono_real hi hle).trans_eq ?_⟩
  rw [lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,abs_of_nonneg hB,mul_comm]

variable [MetricSpace X] [TopologicalSpace.SeparableSpace X]

/-- Finite approximations for all output profiles.
The two regularity bounds give pointwise convergence along
one subsequence. The exponential majorant controls the tails
uniformly in the family. -/
theorem output_nets (v : I → X → ℝ → ℝ) (hB : 0 ≤ B) (hc : 0 < c) (hγ : 0 < γ)
    (hm : ∀ i, Measurable (uncurry (v i)))
    (hb : ∀ i x s, |v i x s| ≤ B * Real.exp (-c * |s|))
    (hx : ∀ i x y s, |v i x s - v i y s| ≤ B * dist x y ^ γ)
    (ht : ∀ i x s t, |s-t| ≤ 1 → |v i x s - v i x t| ≤ B * |s-t|) :
    HasL2Nets (ν.prod volume) (fun i => uncurry (v i)) := by
  apply HasL2Nets.of_pointwise (b := fun p : X × ℝ => B * Real.exp (-c * |p.2|))
    hm (output_majorant ν hc B) (fun i => ae_of_all _ fun p => hb i p.1 p.2)
  intro a
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨id,strictMono_id,fun _ => 0,ae_of_all _ fun p => isEmptyElim p.1⟩
  | inr h =>
    have hu (i : I) (x : X) (s : ℝ) : |v i x s| ≤ B :=
      (hb i x s).trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (abs_nonneg _))))
    obtain ⟨φ,hφ,u,h'⟩ := profile_subsequence (fun n => v (a n)) hB hγ
      (fun n => hu (a n)) (fun n => hx (a n)) (fun n => ht (a n))
    exact ⟨φ,hφ,uncurry u,ae_of_all _ fun p => h' p.1 p.2⟩

end Flows.Framework.TimeMeans
end
