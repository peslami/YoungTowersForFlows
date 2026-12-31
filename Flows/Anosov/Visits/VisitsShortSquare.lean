module

public import Flows.Anosov.Visits.VisitsShortExpansion

/-! # Squared weights on short intervals -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F χ : M → ℝ} {η H G a : ℝ} {K : ℝ≥0} {φ : ℝ → ℝ}


/-- Local square estimate.
Combine the expansion with the common estimates on terminal measures. -/
theorem Cutoff.short_square (h : Cutoff K φ) (hχ : Visit χ)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hh : Framework.HolderControl χ η G)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3)
    (h₀ : φ 0 = 0 ∨ φ = fun _ => 1) :
    ∃ r ε₀ L : ℝ, 0 < r ∧ 0 < ε₀ ∧ 0 < L ∧ ∀ ε ∈ Ioc (0:ℝ) ε₀,
    ∀ U, ∀ hU : U ∈ P.s, ∀ x y b : ℝ, ∀ hxb : x < b, b-x < r →
      ∀ hi : Icc x b ⊆ ball (0:ℝ) U.r, ∀ hy : y ∈ ball (0:ℝ) U.r,
      ∀ D : Set ℝ, Ioo x b ⊆ D → D ⊆ Icc x b → MeasurableSet D →
      let hx := hi (left_mem_Icc.mpr hxb.le)
      let R := disk_origin U (inner_labels U hx) (inner_labels U hy)
      let ν := (B U hU).ν
      let W := fun u => weight A (visits A F χ φ) a ε (R.oU u y) ^ 2
      (∫⁻ u, W u ∂((ν D)⁻¹ • ν.restrict D)) ≤
        (⨅ u : D, W u) * ENNReal.ofReal L := by
  obtain ⟨δ,hδ,g⟩ := h.atlas_estimates hχ B hp he hμ hη hF hh hn ha hm
  obtain ⟨r,l,k,t,hr,hl,hk,ht,hg⟩ := short_expansion B hp hδ
  obtain ⟨h₁,h₂⟩ := g l hl
  obtain ⟨ε₀,L,hε,hL,e⟩ := h.label_square hχ hh hF hη h₀ ha h₁ h₂ hk ht.le
  refine ⟨r,ε₀,L,hr,hε,hL,?_⟩
  intro ε hε' U hU x y b hxb hr' hi hy D hD hD' hM hx R ν W
  let := (B U hU).first
  obtain ⟨hν,hg'⟩ := hg U hU x y b hxb hr' hi hy D hD hD' hM
  apply e ε hε' ν (fun u => R.oU u y) D hM hν _ hg'
  have hc := continuous_strong R isCompact_Icc (hi.trans (inner_labels U)) (inner_labels U hy) 0
  simp only [strong,A.zero] at hc
  exact (hc.mono hD').aemeasurable hM

end Flows.Anosov.Visits
