module

public import Flows.Anosov.Scales.ScalesBothWitnesses
public import Flows.Anosov.Scales.ScalesCases

/-! # Circuit estimates under two witnesses -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}
    {δ l : ℝ} {n : ℕ}

/-- Increasing the allowed margin parameter.
Preserve all conditions on the band. -/
theorem Margins.mono {Q : Band P n l} {η η' : ℝ} (h : Margins Q η) (he : η ≤ η') :
    Margins Q η' := by
  exact ⟨h.horizontal,h.vertical,fun _ hx _ hy => (h.narrow _ hx _ hy).trans_le he,
    fun _ hx _ hy => (h.short _ hx _ hy).trans_le he,h.height⟩

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ]

/-- Transport in the chosen regime.
Use the alternative for the specified mean. -/
theorem carry_witness (P : Parameters A) (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hm : Regime (∫ x, divergence h x ∂μ) δ) (hq : P.q * exp (2*δ) < 1) :
    ∃ σ > 0, ∀ R : TestArc P, Icc R.a R.b ⊆ ball R.y σ →
      ∀ x, R.ForwardWitness h δ x → Carries P h δ := by
  rcases test_alternative P h hd hq hB hp he hμ hm with ⟨σ,hσ,hs⟩|hc
  · exact ⟨σ,hσ,fun R hR x hx => (hs R hR x hx).elim⟩
  exact ⟨1,one_pos,fun _ _ _ _ => hc⟩

/-- Large circuits and nested scales.
Choose uniform constants under two witnesses and zero mean. -/
theorem witness_scales (hs : Exchanged P P') (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hm : (∫ x, divergence h x ∂μ) = 0) (hδ : 0 < δ)
    (hq : P.q * exp (2*δ) < 1) (hq' : P'.q * exp (2*δ) < 1) :
    ∃ σ > 0, ∃ η > 0,
    ∀ W : TestArc P, Icc W.a W.b ⊆ ball W.y σ → ∀ x, W.ForwardWitness h δ x →
    ∀ W' : TestArc P', Icc W'.a W'.b ⊆ ball W'.y σ →
      ∀ x', W'.ForwardWitness (reverse_reference h) δ x' →
    ∀ l > 0, ∀ l' > 0, ∀ m > 0, ∀ B ≥ 0, ∀ T : ℝ,
    ∃ b > 0, ∃ r > 0, ∃ C > 0, ∃ c > 0,
      (∀ᶠ n : ℕ in atTop, ∀ Q : Band P n l,
        Margins Q η → l' ≤ Q.d-Q.c → Q.bothEnds h B δ T →
        ∃ R : Band P' n l', Paired Q R ∧
        ∀ p ∈ Icc Q.c Q.d, ∀ q ∈ Icc Q.c Q.d, m ≤ q-p →
        ∃ i j k t : ℝ,
          Icc i (i+r) ⊆ Icc R.c R.d ∧ Icc j (j+r) ⊆ Icc R.c R.d ∧
          Icc k (k+r) ⊆ Icc p q ∧ Icc t (t+r) ⊆ Icc p q ∧
          ∀ v ∈ Icc i (i+r), ∀ w ∈ Icc j (j+r), ∀ y ∈ Icc k (k+r), ∀ u ∈ Icc t (t+r),
            b*Q.omega ≤ |circuit Q R v w y u|) ∧
      ∀ n k (Q : Band P n l) (D : Band P (n+k) l), Within Q D →
        Margins Q η → Margins D η → l' ≤ Q.d-Q.c → Q.bothEnds h B δ T →
        C⁻¹ * exp (-(C*k)) * Q.omega ≤ D.omega ∧
        D.omega ≤ C * exp (-(c*k)) * Q.omega := by
  have hm' : (∫ p, divergence (reverse_reference h) p ∂μ) = 0 := by
    rw [backward_mean h (reverse_reference h),hm,neg_zero]
  obtain ⟨σ,hσ,hf⟩ := carry_witness P h hd hB hp he hμ (.inr ⟨hm,hδ⟩) hq
  obtain ⟨σ',hσ',hg⟩ := carry_witness P' (reverse_reference h) hd (hs.measured hB)
    (fun t => hp (-t)) (backward_ergodic he) hμ (.inr ⟨hm',hδ⟩) hq'
  obtain ⟨η,hη,hr⟩ := pair_passages P P' hs.1
  obtain ⟨η',hη',hn⟩ := forward_nested hs h hq hq'
  refine ⟨_,lt_min hσ hσ',_,lt_min hη hη',?_⟩
  intro W hW x hx W' hW' x' hx' l hl l' hl' m h₀ B h₁ T
  have h₂ := hf W (hW.trans (ball_subset_ball (min_le_left _ _))) x hx
  have h₃ := hg W' (hW'.trans (ball_subset_ball (min_le_right _ _))) x' hx'
  obtain ⟨b,hb,r,hr',hf'⟩ := large_of_carries P P' h T hl hl' h₁ hq hq' h₂ h₃ h₀
  obtain ⟨C,hC,c,hc,hn'⟩ := hn l hl l' hl' B h₁ T
  refine ⟨b,hb,r,hr',C,hC,c,hc,?_,?_⟩
  · filter_upwards [hf'] with n hv
    intro Q hu hw hg'
    obtain ⟨R,ht⟩ := hr _ _ _ Q (hu.mono (min_le_left _ _)) hw
    refine ⟨R,ht,?_⟩
    rw [ht.omega]
    exact hv Q R ht hg'
  intro n k Q D hw hu hv
  exact hn' n k Q D hw (hu.mono (min_le_right _ _)) (hv.mono (min_le_right _ _))

end Flows.Anosov.Scales
