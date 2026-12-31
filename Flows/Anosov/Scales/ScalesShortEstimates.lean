module

public import Flows.Anosov.Scales.ScalesShortSlices
public import Flows.Anosov.Scales.ScalesWitnessBounds

/-! # Main term and large circuits on short slices -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}
    {δ L : ℝ}

/-- Signed estimate.
Keep the sign of the orientation on every subrectangle. -/
def SignedEstimate (P : Parameters A) (P' : Parameters A.backward)
    (h : Reference A V) (L δ : ℝ) :=
    ∃ r > 0, TracksCores P L r ∧ ∀ l > 0, ∀ l' > 0, ∀ B ≥ 0, ∀ T : ℝ, ∃ C > 0,
    ∀ n (Q : Band P n l), Q.Short r → l' ≤ Q.d-Q.c → Q.bothEnds h B δ T →
    ∃ R : Band P' n l', Paired Q R ∧
      ∀ i ∈ Icc R.c R.d, ∀ j ∈ Icc R.c R.d, ∀ z ∈ Icc Q.c Q.d, ∀ u ∈ Icc Q.c Q.d,
        let α := min P.α P'.α
        let s := |coord Q.S.g n Q.d - coord Q.S.g n Q.c|
        |circuit Q R i j z u - R.fraction i j * Q.fraction z u * (orientation Q R * Q.whole)| ≤
          C*(Q.b-Q.a+s)*|j-i|^α*|u-z|^α ∧
        |circuit Q R i j z u| ≤ C*Q.omega*|j-i|^α*|u-z|^α

/-- Witness estimates.
Combine four-interval persistence and nested scales. -/
def WitnessEstimates (P : Parameters A) (P' : Parameters A.backward)
    (h : Reference A V) (L δ : ℝ) :=
    ∃ σ > 0, ∃ a > 0, TracksCores P L a ∧
    ∀ W : TestArc P, Icc W.a W.b ⊆ ball W.y σ → ∀ x, W.ForwardWitness h δ x →
    ∀ W' : TestArc P', Icc W'.a W'.b ⊆ ball W'.y σ →
      ∀ x', W'.ForwardWitness (reverse_reference h) δ x' →
    ∀ l > 0, ∀ l' > 0, ∀ m > 0, ∀ B ≥ 0, ∀ T : ℝ,
    ∃ b > 0, ∃ r > 0, ∃ C > 0, ∃ c > 0,
      (∀ᶠ n : ℕ in atTop, ∀ Q : Band P n l,
        Q.Short a → l' ≤ Q.d-Q.c → Q.bothEnds h B δ T →
        ∃ R : Band P' n l', Paired Q R ∧
        ∀ p ∈ Icc Q.c Q.d, ∀ q ∈ Icc Q.c Q.d, m ≤ q-p →
        ∃ i j k t : ℝ,
          Icc i (i+r) ⊆ Icc R.c R.d ∧ Icc j (j+r) ⊆ Icc R.c R.d ∧
          Icc k (k+r) ⊆ Icc p q ∧ Icc t (t+r) ⊆ Icc p q ∧
          ∀ v ∈ Icc i (i+r), ∀ w ∈ Icc j (j+r), ∀ y ∈ Icc k (k+r), ∀ u ∈ Icc t (t+r),
            b*Q.omega ≤ |circuit Q R v w y u|) ∧
      ∀ n k (Q : Band P n l) (D : Band P (n+k) l), Within Q D →
        Q.Short a → D.Short a → l' ≤ Q.d-Q.c → Q.bothEnds h B δ T →
        C⁻¹ * exp (-(C*k)) * Q.omega ≤ D.omega ∧
        D.omega ≤ C * exp (-(c*k)) * Q.omega

/-- For Lemma 14.4. Signed estimate for short bands.
Use the common radius giving both margins. -/
theorem short_main_term (hn : Narrow P.s L) (hs : Exchanged P P') (h : Reference A V)
    (hq : P.q * exp (2*δ) < 1) (hq' : P'.q * exp (2*δ) < 1) :
    SignedEstimate P P' h L δ := by
  obtain ⟨η,hη,hf⟩ := forward_main_term hs h hq hq'
  obtain ⟨r,hr,ht,hg⟩ := short_slices P hn hη
  refine ⟨r,hr,ht,?_⟩
  intro l hl l' hl' B hB T
  obtain ⟨C,hC,h₁⟩ := hf l hl l' hl' B hB T
  exact ⟨C,hC,fun n Q hu => h₁ n Q (hg _ n Q hu)⟩

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ]

/-- For Lemma 14.5. Two witnesses on short bands.
Apply the large circuit estimate and nested comparison using that radius. -/
theorem short_witness_scales (hn : Narrow P.s L) (hs : Exchanged P P') (h : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hm : (∫ x, divergence h x ∂μ) = 0) (hδ : 0 < δ)
    (hq : P.q * exp (2*δ) < 1) (hq' : P'.q * exp (2*δ) < 1) :
    WitnessEstimates P P' h L δ := by
  obtain ⟨σ,hσ,η,hη,hf⟩ := witness_scales hs h hd hB hp he hμ hm hδ hq hq'
  obtain ⟨a,ha,ht,hg⟩ := short_slices P hn hη
  refine ⟨σ,hσ,a,ha,ht,?_⟩
  intro W hW x hx W' hW' x' hx' l hl l' hl' m hm' B hB' T
  obtain ⟨b,hb,r,hr,C,hC,c,hc,h₁,h₂⟩ :=
    hf W hW x hx W' hW' x' hx' l hl l' hl' m hm' B hB' T
  refine ⟨b,hb,r,hr,C,hC,c,hc,?_,?_⟩
  · filter_upwards [h₁] with n h₃
    exact fun Q hu => h₃ Q (hg _ _ Q hu)
  exact fun n k Q D hw hu hv => h₂ n k Q D hw (hg _ _ Q hu) (hg _ _ D hv)

end Flows.Anosov.Scales
