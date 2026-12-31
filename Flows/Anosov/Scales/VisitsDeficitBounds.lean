module

public import Flows.Anosov.Scales.VisitsMeasuredReference
public import Flows.Anosov.Visits.VisitsInnerDeficit

/-! # Common deficit and weight estimates -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

variable [MeasurableSpace M] {μ : Measure M}
    {F χ : M → ℝ} {η H G a : ℝ} {K : ℝ≥0} {φ : ℝ → ℝ}

/-- Joint bounds.
Specify the estimates using both the actual weight and its real representative. -/
def DeficitBounds (U : Passage.Box A) (μ : Measure M) (ν : Measure ℝ)
    (I : Set ℝ) (γ : ℝ → M) (G : M → ℝ) (a T : ℝ) : Prop :=
  ν univ = 1 ∧ GlobalTail A μ G a ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Chart M) (u v : ℝ × ℝ) (s : ℝ),
    A.Adapted b → Plante.ShortLift A b u v s → v.1 = u.1 →
      let p := b.symm (u,s)
      let q := b.symm (v,A.advance b u v s)
      (deficit A G a p = ∞ ∧ deficit A G a q = ∞) ∨
        (deficit A G a p ≠ ∞ ∧ deficit A G a q ≠ ∞ ∧
          |(deficit A G a p).toReal - (deficit A G a q).toReal| ≤ C)) ∧
  ∃ ε₀ L C : ℝ, 0 < ε₀ ∧ 0 < L ∧ 0 < C ∧
    (∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ i j : ℝ, i < j → Icc i j ⊆ I →
      ∀ Q : Set ℝ, Ioo i j ⊆ Q → Q ⊆ Icc i j → MeasurableSet Q →
        (∫⁻ u, weight A G a ε (γ u) ^ 2 ∂((ν Q)⁻¹ • ν.restrict Q)) ≤
          (⨅ u : Q, weight A G a ε (γ u) ^ 2) * ENNReal.ofReal L) ∧
    (∀ ε ∈ Ioc (0:ℝ) ε₀, (∫⁻ u, weight A G a ε (γ u) ^ 2 ∂ν) ≤ ENNReal.ofReal C) ∧
    (∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ p, deficit A G a p ≠ ∞ → ∀ s : ℝ, 0 ≤ s →
      deficit A G a (A.act s p) ≠ ∞ ∧
      (weight A G a ε (A.act s p)).toReal / (weight A G a ε p).toReal ∈
        Icc (exp (-a*ε*s)) (exp (ε * total A (fun q => G q - a) s p))) ∧
    ∀ᵐ u ∂ν, u ∈ I ∧ deficit A G a (γ u) ≠ ∞ ∧
      ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ v ∈ labels U, ∀ s : ℝ, |s| ≤ T →
        let p := strong (outer_origin U) ((u,v),s)
        deficit A G a p ≠ ∞ ∧
          (weight A G a ε p).toReal / (weight A G a ε (γ u)).toReal ∈ Icc (exp (-C*ε)) (exp (C*ε))

omit [MeasurableSpace M] in
/-- Actual square integral.
Remove the exceptional set of infinite deficit before comparing integrals. -/
theorem actual_square {ν : Measure ℝ} {γ : ℝ → M} {ε C : ℝ} {I : Set ℝ}
    (he : 0 < ε) (hi : ∀ᵐ u ∂ν, u ∈ I) (hf : ∀ᵐ u ∂ν, deficit A χ a (γ u) ≠ ∞)
    (hw : Integrable (fun u => referenceWeight A χ a I γ ε u ^ 2) ν)
    (hc : (∫ u, referenceWeight A χ a I γ ε u ^ 2 ∂ν) ≤ C) :
    (∫⁻ u, weight A χ a ε (γ u) ^ 2 ∂ν) ≤ ENNReal.ofReal C := by
  have hp := ENNReal.ofReal_le_ofReal hc
  rw [ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ fun u => sq_nonneg _)] at hp
  apply le_trans (le_of_eq (lintegral_congr_ae ?_)) hp
  filter_upwards [reference_ae hi hf he.le,hf] with u hu hu'
  rw [hu,realWeight,← ENNReal.toReal_pow,ENNReal.ofReal_toReal]
  apply ENNReal.pow_ne_top
  simp [weight,hu']

variable [BorelSpace M] [IsFiniteMeasure μ]

/-- Common estimates for both visits.
Combine the ratio and interval estimates with the global tail. -/
theorem Cutoff.bounds (h : Cutoff K φ) (hχ : Visit χ)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hh : Framework.HolderControl χ η G)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3)
    (h₀ : φ 0 = 0 ∨ φ = fun _ => 1)
    (hU : U ∈ P.s) {y : ℝ} (hy : y ∈ ball (0:ℝ) U.r) (t T : ℝ) (hT : 0 ≤ T)
    {x z p q : ℝ} (hx : x < z) (hpq : p < q)
    (hi : Icc x z ⊆ ball (0:ℝ) U.r) (hj : Icc p q ⊆ ball (0:ℝ) U.r) :
    let γ := fun u => strong (outer_origin U) ((u,y),t)
    let ν := firstMarginal (B U hU).m (Icc x z) (Icc p q) (Icc x z)
    DeficitBounds U μ ν (Icc x z) γ (visits A F χ φ) a T := by
  intro γ ν
  unfold DeficitBounds
  have hh₁ :=
    h.inner_deficit hχ B hp he hμ hη hF hh hn ha hm h₀ hU (inner_labels U hy) t hx hpq hi hj
  have hh₂ :=
    h.measured_reference hχ B hp he hμ hη hF hh hn ha hm h₀ hU hy t T hT hx hpq hi hj
  obtain ⟨e,L,he',hL,hw⟩ := hh₁.2.2.2
  obtain ⟨b,C,hb,hC,hr,hf,hb'⟩ := hh₂
  refine ⟨hh₁.1,hh₁.2.1,hh₁.2.2.1,min e b,L,C,lt_min he' hb,hL,hC,
    fun ε hε => hw ε ⟨hε.1,le_trans hε.2 (min_le_left _ _)⟩,?_,
    fun ε hε => hf ε ⟨hε.1,le_trans hε.2 (min_le_right _ _)⟩,?_⟩
  · intro ε hε
    obtain ⟨_,_,_,_,hw',hc⟩ := hr ε ⟨hε.1,le_trans hε.2 (min_le_right _ _)⟩
    exact actual_square (ν := ν) (γ := γ) (I := Icc x z) (χ := visits A F χ φ) (A := A) (a := a)
      hε.1 (hb'.mono fun _ h => h.1) (hb'.mono fun _ h => h.2.1) hw' hc
  refine Filter.Eventually.mono hb' fun u hu => ?_
  refine ⟨hu.1,hu.2.1,?_⟩
  intro ε hε v hv s hv'
  have h := hu.2.2 ε ⟨hε.1,le_trans hε.2 (min_le_right _ _)⟩ v hv s hv'
  have he : referenceWeight A (visits A F χ φ) a (Icc x z) γ ε u =
      realWeight A (visits A F χ φ) a ε γ u := reference_finite hu.1 hu.2.1 hε.1.le
  refine ⟨h.1,?_⟩
  have hp := h.2
  rw [he] at hp
  exact hp

end Flows.Anosov.Visits
