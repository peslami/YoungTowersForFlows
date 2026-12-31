module

public import Flows.Anosov.Visits.VisitsSmallerSquare

/-! # Weight estimates in the measured box -/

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

/-- For Lemma 12.5. Flow and box ratios.
Use one exceptional set of labels for all bounded phases, stable labels and admissible exponents. -/
theorem Cutoff.box_weights (h : Cutoff K φ) (hχ : Visit χ)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hh : Framework.HolderControl χ η G)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3)
    (hU : U ∈ P.s) {y : ℝ} (hy : y ∈ labels U) (t T : ℝ) (hT : 0 ≤ T)
    {D : Set ℝ} (hD : D ⊆ closedBall (0:ℝ) U.r) (hd : MeasurableSet D)
    (hν : (B U hU).ν D ≠ 0) :
    let γ := fun u => strong (outer_origin U) ((u,y),t)
    let ν := (B U hU).ν
    let νD := (ν D)⁻¹ • ν.restrict D
    let G := visits A F χ φ
    let w := fun ε p => (weight A G a ε p).toReal
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ p, deficit A G a p ≠ ∞ → ∀ s : ℝ, 0 ≤ s →
        deficit A G a (A.act s p) ≠ ∞ ∧ w ε (A.act s p) / w ε p ∈
          Icc (exp (-a*ε*s)) (exp (ε * total A (fun q => G q - a) s p))) ∧
      (∀ᵐ u ∂νD, deficit A G a (γ u) ≠ ∞ ∧
        ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ z ∈ labels U, ∀ s : ℝ, |s| ≤ T →
          let p := strong (outer_origin U) ((u,z),s)
          deficit A G a p ≠ ∞ ∧
            w ε p / w ε (γ u) ∈ Icc (exp (-C*ε)) (exp (C*ε))) ∧
      ∀ ε ∈ Ioc (0:ℝ) ε₀, (∫ u, w ε (γ u) ^ 2 ∂νD) ≤ C := by
  intro γ ν νD G w
  let := (B U hU).first
  have hv := h.visit hχ A (hF.continuous hη)
  obtain ⟨δ,hδ,hb⟩ := h.box_estimates hχ (B U hU) hp he hμ (covered_product B) hη hF hh hn ha hm
  obtain ⟨ρ,hρ,hw⟩ := hv.full_reference (ν := ν) (a := a) hδ
    (fun l hl => (hb l hl).2) hy t
  obtain ⟨L,hL,hg⟩ := h.box_total hχ hη hF hh hy t T hT
  have hI : D ⊆ labels U := hD.trans
    (closedBall_subset_closedBall (by linarith [U.pos] : U.r ≤ 2*U.r))
  have hc : AEMeasurable γ νD :=
    (((continuous_strong (outer_origin U) (isCompact_closedBall _ _ : IsCompact (labels U))
      Subset.rfl hy t).mono hI).aemeasurable hd).smul_measure _
  let W := ∫⁻ u, weight A G a ρ (γ u) ∂νD
  have hf : W < ∞ := by
    unfold W νD
    rw [lintegral_smul_measure,smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hν))
      ((lintegral_mono_set hD).trans_lt hw)
  let C := L+W.toReal+1
  have hC : L ≤ C := by unfold C; linarith [ENNReal.toReal_nonneg (a := W)]
  refine ⟨ρ/2,C,by positivity,by unfold C; positivity,?_,?_,?_⟩
  · exact fun ε hε p hfin s hs => hv.ratio ha.le hs hε.1.le hfin
  · have hm := (hv.weight_measurable A a ρ).comp_aemeasurable hc
    have hu : ∀ᵐ u ∂νD, u ∈ D := Measure.ae_smul_measure (ae_restrict_mem hd) _
    filter_upwards [hu,ae_lt_top' hm hf.ne] with u hu hf'
    have hfin : deficit A G a (γ u) ≠ ∞ := by
      intro hh'
      change weight A G a ρ (γ u) < ∞ at hf'
      simp [weight,hh'] at hf'
    refine ⟨hfin,?_⟩
    intro ε hε z hz s hs
    exact weight_quotient (fun r hr => (hg u (hI hu) z hz s hs r hr).trans hC) hfin hε.1.le
  intro ε hε
  exact (hv.smaller_square (ε := ε) hc hf (by linarith [hε.2])).trans (show W.toReal ≤ C by
    unfold C; linarith)

end Flows.Anosov.Visits
