module

public import Flows.Anosov.Scales.ScalesTrackedWitness
public import Flows.Anosov.Scales.ScalesAlternatives

/-! # Existence of a tracked witness -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {V : Volume M} {δ : ℝ}

/-- Tracked witness.
Select the test arc and label together with tracking data. -/
def HasWitness (P : Parameters A) (h : Reference A V) (δ : ℝ) :=
  ∃ (R : TestArc P) (x : ℝ), TrackedAt R x ∧ R.ForwardWitness h δ x

/-- Arbitrarily short witnesses.
Preserve admissibility after shortening. -/
theorem HasWitness.short (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hw : HasWitness P h δ) {ε : ℝ} (he : 0 < ε) :
    ∃ R : TestArc P, R.s = 0 ∧ Icc R.a R.b ⊆ ball R.y ε ∧
      ∃ x, TrackedAt R x ∧ R.ForwardWitness h δ x := by
  obtain ⟨R,x,ht,hy⟩ := hw
  obtain ⟨S,_,hs,_,hi,hf⟩ := ht.witness h hd hy (lt_min he P.short)
  exact ⟨S,hs,hi.trans (ball_subset_ball (min_le_left _ _)),x,
    tracked_at hf.1 (hi.trans (ball_subset_ball (min_le_right _ _))),hf⟩

/-- Absence criterion.
Show equivalence with nonexistence of tracked witnesses. -/
theorem no_witness_iff (P : Parameters A) (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target) :
    NoWitness P h δ ↔ ¬ HasWitness P h δ := by
  constructor
  · rintro ⟨ε,he,hf⟩ hw
    obtain ⟨R,_,hi,x,_,hy⟩ := hw.short h hd he
    exact hf R hi x hy
  intro hn
  exact ⟨P.δ,P.short,fun R hi x hw => hn ⟨R,x,tracked_at hw.1 hi,hw⟩⟩

/-- Transport from existence.
Use one witnessing arc before choosing the target. -/
theorem HasWitness.carries (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hw : HasWitness P h δ)
    (hc : ∃ ε > 0, ∀ W : TestArc P, Icc W.a W.b ⊆ ball W.y ε →
      ∀ y, W.ForwardWitness h δ y → Carries P h δ) :
    Carries P h δ := by
  obtain ⟨R,x,ht,hy⟩ := hw
  exact ht.carries h hd hy hc

end Flows.Anosov.Scales
