module

public import Flows.Anosov.Visits.VisitsPositivity

/-! # A fixed cutoff near the witness -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open scoped NNReal
variable {φ : ℝ → ℝ} {χ : M → ℝ} {K : ℝ≥0} {η ν : ℝ} {x : M}

/-- Bound on the positive set.
Use the vanishing of the cutoff on a neighborhood of zero. -/
theorem cutoff_bound (hp : ∀ᶠ u in 𝓝[≥] (0:ℝ), φ u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ≥0∞, φ z.toReal⁻¹ ≠ 0 → z ≤ ENNReal.ofReal C := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp hp
  refine ⟨r⁻¹,inv_pos.mpr hr,fun z hz => ?_⟩
  have hn : r ≤ z.toReal⁻¹ := by
    by_contra! hh
    apply hz
    have hpos := inv_nonneg.mpr (ENNReal.toReal_nonneg (a := z))
    exact h ⟨Metric.mem_ball.mpr (by simpa [Real.dist_eq,abs_of_nonneg hpos] using hh),hpos⟩
  have hf : z ≠ ∞ := by
    intro he
    simp [he] at hn
    exact hr.not_ge hn
  have hb := inv_anti₀ hr hn
  rw [inv_inv] at hb
  exact (ENNReal.ofReal_toReal hf).symm.trans_le (ENNReal.ofReal_le_ofReal hb)

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Witness neighborhoods.
Retain positive measure after shrinking the neighborhood. -/
theorem Cutoff.witness (h : Cutoff K φ) (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hν : 0 < ν) (hx : improper A F x ≠ ∞) (hp : ∀ᶠ u in 𝓝 (reciprocal A F x), φ u = 1)
    (hz : ∀ᶠ u in 𝓝[≥] (0:ℝ), φ u = 0) (ha : Pullbacks A μ F x ν) :
    ∃ C : ℝ, 0 < C ∧
      (∀ χ : M → ℝ, ∀ p, 0 < visits A F χ φ p → improper A F p ≤ ENNReal.ofReal C) ∧
      ∀ U : Set M, IsOpen U → x ∈ U → 0 < μ {y | y ∈ U ∧ 0 < φ (reciprocal A F y)} := by
  obtain ⟨C,hC,hc⟩ := cutoff_bound hz
  refine ⟨C,hC,?_,?_⟩
  · intro f p hv
    apply hc
    exact right_ne_zero_of_mul hv.ne'
  intro U hu hU
  refine (h.positive_set hF he hν hx hp ha hu hU).trans_le (measure_mono ?_)
  exact fun y hy => ⟨hy.1,zero_lt_one.trans_eq hy.2.symm⟩

end Flows.Anosov.Visits
