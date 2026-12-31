module

public import Flows.Anosov.Orientation.OrientationWord
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # A bounded additive error in entropy -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Cells

/-- Comparison of entropy rates.
Divide by word length and apply convergence of the subadditive averages. -/
theorem rate {u v : ℕ → ℝ} {c : ℝ} (hv : Subadditive v) (hp : ∀ n, 0 ≤ v n)
    (h : ∀ n, u n ≤ v n + c) :
    (⨅ n : ℕ, ((u (n+1) / ((n:ℝ)+1) : ℝ) : EReal)) ≤
      ⨅ n : ℕ, ((v (n+1) / ((n:ℝ)+1) : ℝ) : EReal) := by
  have hb : BddBelow (range fun n => v n / n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (hp n) (by positivity)
  refine le_trans (b := (hv.lim:EReal)) ?_ ?_
  · have ht := (hv.tendsto_lim hb).add (tendsto_const_div_atTop_nhds_zero_nat c)
    rw [add_zero] at ht
    apply ge_of_tendsto (EReal.tendsto_coe.mpr ht)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine le_trans (iInf_le (fun n : ℕ => ((u (n+1) / ((n:ℝ)+1) : ℝ) : EReal)) m) (EReal.coe_le_coe ?_)
    rw [Nat.cast_succ,← add_div]
    exact div_le_div_of_nonneg_right (h _) (by positivity)
  refine le_iInf fun n => EReal.coe_le_coe ?_
  simpa only [Nat.cast_succ] using hv.lim_le_div hb (Nat.succ_ne_zero n)

end Flows.Anosov.Cells
