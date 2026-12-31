module

public import Flows.Anosov.Visits.VisitsReferenceShift

/-! # Short reference intervals -/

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



/-- Square bound on short reference intervals.
Hold the stable label and common phase fixed. -/
theorem Cutoff.reference_short (h : Cutoff K φ) (hχ : Visit χ)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hh : Framework.HolderControl χ η G)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3)
    (h₀ : φ 0 = 0 ∨ φ = fun _ => 1)
    (hU : U ∈ P.s) {y : ℝ} (hy : y ∈ ball (0:ℝ) U.r) (t : ℝ) :
    ∃ r ε₀ L : ℝ, 0 < r ∧ 0 < ε₀ ∧ 0 < L ∧ ∀ ε ∈ Ioc (0:ℝ) ε₀,
    ∀ x b : ℝ, x < b → b-x < r → Icc x b ⊆ ball (0:ℝ) U.r →
      ∀ D : Set ℝ, Ioo x b ⊆ D → D ⊆ Icc x b → MeasurableSet D →
      let ν := (B U hU).ν
      let W := fun u => weight A (visits A F χ φ) a ε (strong (outer_origin U) ((u,y),t)) ^ 2
      (∫⁻ u, W u ∂((ν D)⁻¹ • ν.restrict D)) ≤
        (⨅ u : D, W u) * ENNReal.ofReal L := by
  obtain ⟨r,ε₀,L,hr,he',hL,g⟩ := h.short_square hχ B hp he hμ hη hF hh hn ha hm h₀
  obtain ⟨T,_,hT⟩ := disk_bound U t
  refine ⟨r,ε₀,(exp (2*T*ε₀) ^ 2)^2 * L,hr,he',by positivity,?_⟩
  intro ε hε x b hxb hb hi D h₁ h₂ hM
  have hx := inner_labels U (hi (left_mem_Icc.mpr hxb.le))
  have hy' := inner_labels U hy
  have hg := g ε hε U hU x y b hxb hb hi hy D h₁ h₂ hM
  have hv := h.visit hχ A (hF.continuous hη)
  exact hv.shift_square hM hε (hT x hx y hy')
    (fun u hu => disk_translate hx (inner_labels U (hi (h₂ hu))) hy' t) hg

end Flows.Anosov.Visits
