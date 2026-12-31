module

public import Flows.Framework.Cancellation.OriginalTranslation

/-! # A finite average of normalized height differences -/

@[expose] public section
open MeasureTheory Set Function
open scoped ENNReal
namespace Flows.Framework
noncomputable section

/-- Average of successive translates.
At a fixed base point `p`, average the profile `W p` over the first
`N` heights starting at `s` with increment `t`. The empty average is zero. -/
def heightStepAverage {Ω : Type*} (W : Ω → ℝ → ℝ) (N : ℕ) (t : ℝ) (p : Ω) (s : ℝ) :=
  (N : ℝ)⁻¹ * ∑ e ∈ Finset.range N, W p (s + e*t)

namespace YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {m : Measure (X × (ℕ → ι))}
    {v : X → ℝ → ℝ} {α r C D γ a η t : ℝ} {N : ℕ}

/-- Sum of successive differences.
The final height at each step is the initial height at the next step. -/
theorem entryDifference_sum (B : Boxes.Data X (ℕ → ι)) (v : X → ℝ → ℝ)
    (n i : ℕ) (η t : ℝ) (p : X × (ℕ → ι)) (s : ℝ) (N : ℕ) :
    (∑ e ∈ Finset.range N, V.entryDifference B v n i η t p (s + e*t)) =
      t^(-η) * (V.entryIterate B v n i p s - V.entryIterate B v n i p (s + N*t)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,entryDifference,Nat.cast_succ,add_mul,one_mul,
      ← add_assoc,← mul_add,sub_add_sub_cancel]

/-- Normalization at the longer increment.
Express the finite average at increment `t` in terms of the
normalized difference at increment `N*t`. -/
theorem entryDifference_average (B : Boxes.Data X (ℕ → ι)) (v : X → ℝ → ℝ)
    (n i : ℕ) (η : ℝ) (ht : 0 < t) (hN : 0 < N) (p : X × (ℕ → ι)) (s : ℝ) :
    heightStepAverage (V.entryDifference B v n i η t) N t p s =
      (N : ℝ)^(η-1) * V.entryDifference B v n i η (N*t) p s := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [heightStepAverage,V.entryDifference_sum,entryDifference,Real.mul_rpow hp.le ht.le,
    Real.rpow_sub hp,Real.rpow_one,Real.rpow_neg hp.le]
  have he : (N : ℝ)^η ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  field_simp

/-- Norm of the finite average.
When the longer increment `N*t` is at most one, its normalized
difference contributes to the supremum defining the entry width.
Keep the original finite base measure `m` in both norms. -/
theorem entryDifference_average_bound [IsFiniteMeasure m]
    (h : Boxes.Geometry ν μ Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (he : 0 ≤ η) (he' : η ≤ 1) (n i : ℕ) (ht : 0 < t) (hN : 0 < N) (hu : N*t ≤ 1) :
    let W := heightStepAverage (V.entryDifference B v n i η t) N t
    Integrable (fun z => uncurry W z ^ 2) (m.prod volume) ∧
      productHeight m W ≤ (N : ℝ)^(η-1) * V.entryWidth m B v n i η := by
  intro W
  let F := V.entryDifference B v n i η (N*t)
  let c := (N : ℝ)^(η-1)
  have hp : 0 ≤ c := by unfold c; positivity
  obtain ⟨hi,hf⟩ := (V.entryWidth_bounds (m := m) h hv hc ha he he' n i).2
    (N*t) ⟨by positivity,hu⟩
  have hw : (fun z => uncurry W z ^ 2) = (fun z => c^2 * uncurry F z ^ 2) := by
    funext z
    change W z.1 z.2 ^ 2 = c^2 * F z.1 z.2 ^ 2
    rw [show W z.1 z.2 = c * F z.1 z.2 from
      V.entryDifference_average B v n i η ht hN z.1 z.2,mul_pow]
  refine ⟨hw.symm ▸ hi.const_mul (c^2),?_⟩
  rw [productHeight,hw,integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp]
  exact mul_le_mul_of_nonneg_left hf hp

end YoungStructure.Realization
end
end Flows.Framework
