module

public import Flows.Framework.Decay.RecoveryExponent

/-! # Integration of the recovery coefficients over the past -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.Recovery
noncomputable section
variable {C c p a r B : ℝ} {k i : ℕ}
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- Upper bound for a window coefficient.
Use the actual height norm and the uniform bound for the Sobolev
norm. This needs only measurability of the height norm. -/
def coefficient (C p : ℝ) (i : ℕ) (v : ℝ) : ℝ :=
  min v ((2:ℝ)⁻¹ ^ i * (C * Real.exp (C*p)))

/-- Integrable coefficients.
The minimum is bounded by the integrable height norm in absolute
value, including for signed inputs. -/
theorem coefficient_integrable {v : Y → ℝ} (hv : Integrable v μ) (hC : 0 < C)
    (p : ℝ) (i : ℕ) : Integrable (fun y => coefficient C p i (v y)) μ := by
  refine hv.abs.mono' (hv.aestronglyMeasurable.inf aestronglyMeasurable_const) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs]
  unfold coefficient
  exact abs_le.mpr ⟨le_min (neg_abs_le _) (by
    exact (neg_nonpos.mpr (abs_nonneg (v y))).trans (by positivity)),
    (min_le_left _ _).trans (le_abs_self _)⟩

/-- Integrated coefficients.
Integrate over the normalized past measure for each fixed level.
The separate integral bounds permit interpolation after summing
over the finitely many recovery terms. -/
theorem integrated (hμ : μ univ = 1) (hC : 0 < C) (hc : 0 < c)
    (ha : a ≤ c/4) (ha' : a*(C+c) ≤ c/2*Real.log 2) (hk : (k : ℝ)+1 ≤ p)
    {v : ℕ → Y → ℝ} (hv : ∀ e ≤ k, Integrable (v e) μ)
    (hs : (∑ e ∈ Finset.range (k+1), ∫ y, v e y ∂μ) ≤ C*Real.exp (-c*p)) (i : ℕ) :
    p^2 * (∑ e ∈ Finset.range (k+1), ∫ y, coefficient C p i (v e y) ∂μ) ≤
      (12/c)^3 * C * Real.exp (-a*(p+i)) := by
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  refine absorb hC hc ha ha' hk (i := i) ?_ ?_
  · refine (Finset.sum_le_sum fun e he => ?_).trans hs
    have h := hv e (Nat.le_of_lt_succ (Finset.mem_range.mp he))
    exact integral_mono (coefficient_integrable h hC p i) h (fun _ => min_le_left _ _)
  let b := (2:ℝ)⁻¹ ^ i * (C * Real.exp (C*p))
  have he : ∑ _e ∈ Finset.range (k+1), ∫ _y : Y, b ∂μ = ((k : ℝ)+1)*b := by
    simp [integral_const,Measure.real,hμ]
  refine le_trans (Finset.sum_le_sum ?_) he.le
  intro e he'
  have h := hv e (Nat.le_of_lt_succ (Finset.mem_range.mp he'))
  exact integral_mono (coefficient_integrable h hC p i) (integrable_const b)
    (fun _ => min_le_right _ _)

end
end Flows.Framework.Recovery
