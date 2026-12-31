module

public import Flows.Anosov.Visits.VisitsRealWeight

/-! # Reference weights for the stopping construction -/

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





/-- Integrability and assigned intervals.
Keep the exceptional set independent of the interval. -/
theorem Cutoff.reference_weights (h : Cutoff K φ) (hχ : Visit χ)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hh : Framework.HolderControl χ η G)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3)
    (h₀ : φ 0 = 0 ∨ φ = fun _ => 1)
    (hU : U ∈ P.s) {y : ℝ} (hy : y ∈ ball (0:ℝ) U.r) (t : ℝ) :
    let γ := fun u => strong (outer_origin U) ((u,y),t)
    let ν := (B U hU).ν
    let I := closedBall (0:ℝ) U.r
    let w := fun ε => realWeight A (visits A F χ φ) a ε γ
    ∃ ε₀ L : ℝ, 0 < ε₀ ∧ 0 < L ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, IntegrableOn (w ε) I ν ∧ IntegrableOn (fun u => w ε u ^ 2) I ν) ∧
      ∀ᵐ u ∂ν.restrict I, deficit A (visits A F χ φ) a (γ u) ≠ ∞ ∧
        ∀ ε ∈ Ioc (0:ℝ) ε₀, 1 ≤ w ε u ∧
          ∀ x b : ℝ, x < b → Icc x b ⊆ ball (0:ℝ) U.r →
          ∀ D : Set ℝ, Ioo x b ⊆ D → D ⊆ Icc x b → MeasurableSet D → u ∈ D →
            (∫ v in D, w ε v ^ 2 ∂ν) ≤ L * w ε u ^ 2 * ν.real D := by
  intro γ ν I w
  let := (B U hU).first
  obtain ⟨ε₀,L,hε,hL,hw,g⟩ := h.reference_square hχ B hp he hμ hη hF hh hn ha hm h₀ hU hy t
  have hv := h.visit hχ A (hF.continuous hη)
  have hI : I ⊆ (outer_origin U).I :=
    closedBall_subset_closedBall (by linarith [U.pos] : U.r ≤ 2*U.r)
  have hc : AEMeasurable γ (ν.restrict I) :=
    (continuous_strong (outer_origin U) (isCompact_closedBall _ _) hI (inner_labels U hy) t
      ).aemeasurable measurableSet_closedBall
  let C := ∫⁻ u in I, weight A (visits A F χ φ) a (2*ε₀) (γ u) ∂ν
  have hC : C ≠ ∞ := hw.ne
  have hj : (∫⁻ p, weight A (visits A F χ φ) a (2*ε₀) p ∂(ν.restrict I).map γ) ≤
      ENNReal.ofReal C.toReal := by
    rw [lintegral_map' (hv.weight_measurable A a _).aemeasurable hc,ENNReal.ofReal_toReal hC]
  refine ⟨ε₀,L,hε,hL,?_,?_⟩
  · intro ε he'
    constructor
    · have h' := hv.label_power hc (n := 1) (ε := ε)
        (by push_cast; linarith [he'.2]) hj
      simp only [pow_one] at h'
      exact h'
    exact hv.label_power hc (n := 2) (by push_cast; linarith [he'.2]) hj
  have hf := (hv.tail A (by positivity) ENNReal.toReal_nonneg hj).1
  filter_upwards [ae_of_ae_map hc hf] with u hu
  refine ⟨hu,?_⟩
  intro ε hε'
  have ht : weight A (visits A F χ φ) a ε (γ u) ≠ ∞ := by simp [weight,hu]
  constructor
  · have h' := ENNReal.toReal_mono ht (weight_ge_one A _ _ hε'.1.le _)
    rw [ENNReal.toReal_one] at h'
    exact h'
  intro x b hxb hi D h₁ h₂ hM hu'
  have hD : D ⊆ I := h₂.trans (hi.trans ball_subset_closedBall)
  have hp' : 0 < ν.real D := assigned_positive (B U hU).horizontal hxb hi h₁
  have hp : ν D ≠ 0 := fun h' => hp'.ne' (by simp [Measure.real_def,h'])
  have hr : (ν.restrict I) D = ν D := by
    rw [Measure.restrict_apply hM,inter_eq_self_of_subset_left hD]
  have hs := g ε hε' x b hxb hi D h₁ h₂ hM
  have hh' := read_square ((hv.weight_measurable A a ε).comp_aemeasurable hc)
    hL.le hu' ht (show (ν.restrict I) D ≠ 0 by rwa [hr]) (by
      rw [hr,Measure.restrict_restrict_of_subset hD]
      exact hs)
  rw [Measure.real_def,hr,Measure.restrict_restrict_of_subset hD] at hh'
  exact hh'

end Flows.Anosov.Visits
