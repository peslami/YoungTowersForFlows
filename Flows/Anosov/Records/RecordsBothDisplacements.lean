module

public import Flows.Anosov.Records.RecordsReferenceLevel
public import Flows.Anosov.Records.RecordsUniformDisplacements
public import Flows.Anosov.Visits.VisitsMarginalWeights

/-! # Displacements in the presence of two witnesses -/

@[expose] public section
open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
open Flows Visits Transverse Real
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {δ L : ℝ}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}

/-- For Lemma 15.2. Two witnesses.
Apply the record estimate to the actual visit weights. -/
theorem both_displacements
    (hs : ∀ U ∈ P.s, exchange U ∈ P'.s) (hn : Narrow P.s L)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V) (hd : ∀ W : Chart M, Flow.Normal.Smooth W → ContDiffOn ℝ 2 (chartDensity V W) W.target)
    (hm : (∫ x, divergence v x ∂μ) = 0) (hδ : 0 < δ)
    (he₁ : P.q * exp (2*δ) < 1) (he₂ : P'.q * exp (2*δ) < 1)
    (hf : Carries P v δ) (hg : Carries P' (reverse_reference v) δ) (T : ℝ) :
    ∃ e > 0, ∀ U, ∀ hU : U ∈ P.s, L ≤ U.r → ∀ t : ℝ,
    ∀ (I : ArcCell) (x y a d p q : ℝ), a < d → p < q → Icc p q ⊆ Icc a d →
      |t+(outer_origin U).u x y| ≤ T →
      x ∈ I.closed → y ∈ Icc a d →
      I.closed ⊆ ball (0:ℝ) U.r → Icc a d ⊆ ball (0:ℝ) U.r →
      I.closed ⊆ ball x e → Icc a d ⊆ ball y e →
      let F := signed (divergence v) δ true
      let γ := fun r => strong (outer_origin U) ((r,y),t)
      let ν := firstMarginal (B U hU).m I.closed (Icc p q) I.closed
      let σ := secondMarginal (B U hU).m I.closed (Icc p q) (Icc p q)
      ∀ K : ℝ≥0, ∀ φ : ℝ → ℝ, Cutoff K φ → (∀ᶠ u in 𝓝[≥] (0:ℝ), φ u = 0) →
      ∃ C₀ > 0, ∀ c ≥ C₀, ∀ χ : M → ℝ, Visit χ → (∃ G, Framework.HolderControl χ 1 G) →
      tsupport χ ⊆ U.core →
      let X := fun r => (U.b r).1.1
      let Z := X '' (tsupport χ ∩ {p | improper A F p ≤ ENNReal.ofReal c})
      IsCompact Z ∧ X '' {p | 0 < visits A F χ φ p} ⊆ Z ∧
        (Z ⊆ interior I.closed → ∀ a₀ > 0, a₀ < (∫ p, visits A F χ φ p ∂μ)/3 →
          Displacements (A.coefficients U.b).time I.closed (Icc a d) Z ν σ
            (fun ε => realWeight A (visits A F χ φ) a₀ ε γ)) := by
  obtain ⟨e,he',g⟩ := uniform_displacements hs hn B hp he hμ v hd hm hδ he₁ he₂ hf hg T
  refine ⟨e,he',?_⟩
  intro U hU hL t I x y a d p q had hpq hj ht hx hy hI hJ hI' hJ' F γ ν σ K φ hφ h₀
  obtain ⟨_,H,hf'⟩ := divergence_holder v hd
  have hF := signed_holder hf' δ true
  have hy' := inner_labels U (hJ hy)
  obtain ⟨C₀,hC₀,h⟩ := reference_level one_pos hF h₀ hy' t
  refine ⟨C₀,hC₀,?_⟩
  intro c hc χ hχ hχ' hsupport X Z
  obtain ⟨hk,hZ,hlevel⟩ := h c hc χ hsupport
  refine ⟨hk,hZ,?_⟩
  intro hi a₀ ha hmean
  obtain ⟨b,hb,hz⟩ := hlevel I hi x (inner_labels U (hI hx))
  let _ := A.compact
  have hi' : Integrable (divergence v) μ :=
    (hf'.continuous one_pos).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn' := signed_negative hμ hi' (δ := δ) (Or.inr ⟨hm,hδ⟩) true (Or.inl rfl)
  obtain ⟨G,hG⟩ := hχ'
  obtain ⟨_,ε₀,C,hε,hC,hw,hu⟩ := hφ.marginal_weights hχ B hp he hμ one_pos hF hG hn'
    ha hmean (Or.inl (h₀.self_of_nhdsWithin self_mem_Ici)) hU (hJ hy) t I.lt hpq hI
    (hj.trans hJ)
  apply g U hU hL _ ht I x y a d p q had hpq hj hx hy hI hJ hI' hJ' Z hk.measurableSet
    b hb hz ε₀ C hε hC.le
  intro ε hε'
  refine ⟨(hw ε hε').1,(hw ε hε').2,?_,?_⟩
  · exact hu.mono fun _ hu' => zero_lt_one.trans_le (hu'.2 ε hε').1
  filter_upwards [hu] with z hz'
  intro Q hQ hQ'
  exact (hz'.2 ε hε').2 Q.left Q.right Q.lt hQ Q.labels Ioo_subset_Ico_self
    Ico_subset_Icc_self measurableSet_Ico hQ'

end Flows.Anosov.Records
