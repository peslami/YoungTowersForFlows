module

public import Flows.Anosov.Scales.VisitsProjectedLevel

/-! # One-sided bounds over the projected level -/

@[expose] public section
open Set Metric Real Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M}

/-- One-sided estimates for the cutoff.
Use a compact set of labels and a single threshold for their reference points. -/
theorem projected_one_end (P : Parameters A) (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hf : Carries P h 0) :
    ∀ U ∈ P.s, ∀ I : Set ℝ, I ⊆ ball (0:ℝ) U.r →
      ∀ c d p q : ℝ, c < d → p < q → Icc c d ⊆ ball (0:ℝ) U.r →
      Icc p q ⊆ Icc c d → ∀ y ∈ Icc c d, ∀ t : ℝ,
      ∀ φ : ℝ → ℝ, (∀ᶠ u in 𝓝[≥] (0:ℝ), φ u = 0) →
      ∃ C₀ B : ℝ, 0 < C₀ ∧ 0 < B ∧ ∀ D ≥ C₀, ∀ χ : M → ℝ, tsupport χ ⊆ U.core →
        let F := Visits.signed (divergence h) 0 true
        let X := fun p => (U.b p).1.1
        let Z := X '' (tsupport χ ∩ {p | improper A F p ≤ ENNReal.ofReal D})
        IsCompact Z ∧ Z ⊆ ball (0:ℝ) U.r ∧ X '' {p | 0 < visits A F χ φ p} ⊆ Z ∧
          (∀ x ∈ Z, improper A F (strong (outer_origin U) ((x,y),t)) ≤
            ENNReal.ofReal (B*D)) ∧ OneEnd U I Z c d p q P.α := by
  obtain ⟨_,H,hH⟩ := divergence_holder h hd
  intro U hU I hi c d p q hcd hpq hj hJ y hy t φ hφ
  have hy' := inner_labels U (hj hy)
  obtain ⟨C₀,B,h₀,hB,hL⟩ :=
    projected_level zero_lt_one (signed_holder hH 0 true) hφ hy' t
  refine ⟨C₀,B,h₀,hB,?_⟩
  intro D hD χ hχ F X Z
  obtain ⟨hc,hz,hv,hb⟩ := hL D hD χ hχ
  exact ⟨hc,hz,hv,hb,full_one_end P h hd hf hU hi hcd hpq hj hJ hχ (h₀.le.trans hD)⟩

end Flows.Anosov.Scales
