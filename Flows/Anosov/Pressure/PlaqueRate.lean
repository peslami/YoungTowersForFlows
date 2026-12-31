module

public import Flows.Anosov.Pressure.PlaquePartition
public import Mathlib.Analysis.Subadditive

/-! # Growth rate of weighted separated sums -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

open scoped Topology

/-- Exponential growth rate.
The distortion error enters once per cut, so adding it to the logarithm
gives a subadditive sequence. A single point bounds its averages below. -/
theorem partition_rate (hn : C.Nonempty) (hu : ∀ D ∈ C, D.UnitLine) (hc : Translated C)
    (ha : 0 < a) (hf : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r) :
    ∃ P : ℝ, Tendsto (fun n : ℕ => log (partitionSum C φ r n) / n) atTop (𝓝 P) ∧
      ∀ n : ℕ, 0 < n →
        exp (n*P - K / (a*α) * r^α) ≤ partitionSum C φ r n := by
  let b := K / (a*α) * r^α
  let u := fun n : ℕ => log (partitionSum C φ r n) + b
  have hpos (n : ℕ) := partition_pos hn hu ha (hf.continuous hα) hr (Nat.cast_nonneg n)
  have hadd : Subadditive u := by
    intro n m
    have hh := log_le_log (partition_pos hn hu ha (hf.continuous hα) hr
      (add_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m)))
      (partition_add hn hu hc ha hf hα hr (Nat.cast_nonneg n) (Nat.cast_nonneg m))
    rw [log_mul (mul_pos (exp_pos _) (hpos m)).ne' (hpos n).ne',
      log_mul (exp_pos _).ne' (hpos m).ne',log_exp] at hh
    unfold u b
    rw [Nat.cast_add]
    linarith only [hh]
  have hb : BddBelow (range fun n => u n / n) := by
    obtain ⟨D,hD⟩ := hn
    refine ⟨-K,?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases hn' : n = 0
    · simpa [hn'] using hf.nonneg
    have hp : 0 < (n:ℝ) := by positivity
    obtain ⟨E,hE,q,G,hG,hs,he⟩ := single_mem (φ := φ) (t := n) hD hr 0
    have hw := partition_bound hu ha (hf.continuous hα) hr hp.le E hE q G hG hs
    rw [he,weight] at hw
    have hl := log_le_log (exp_pos _) hw
    rw [log_exp,logCost,mul_zero,sub_zero] at hl
    have ht := Visits.total_bound A hf.bound n (D.point 0)
    rw [abs_of_pos hp] at ht
    have hK := hf.nonneg
    have hB : 0 ≤ b := by unfold b; positivity
    rw [le_div_iff₀ hp]
    unfold u
    linarith only [hl,(abs_le.mp ht).1,hB]
  refine ⟨hadd.lim,?_,?_⟩
  · have ht := (hadd.tendsto_lim hb).sub (tendsto_const_div_atTop_nhds_zero_nat b)
    simpa only [u,add_div,add_sub_cancel_right,sub_zero] using ht
  intro n hn'
  have hp : 0 < (n:ℝ) := by positivity
  have hh := (le_div_iff₀ hp).mp (hadd.lim_le_div hb hn'.ne')
  unfold u b at hh
  exact (exp_le_exp.mpr (show _ ≤ log (partitionSum C φ r n) by linarith only [hh])).trans_eq
    (exp_log (hpos n))


end Flows.Anosov.Flow.LeafDistance
