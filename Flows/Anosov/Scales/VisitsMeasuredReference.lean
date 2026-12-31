module

public import Flows.Anosov.Scales.VisitsReferenceWeight
public import Flows.Anosov.Visits.VisitsDiskMarginals
public import Flows.Anosov.Visits.VisitsMarginalWeights
public import Flows.Anosov.Visits.VisitsBoxWeights

/-! # A common representative for measured reference arcs -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flows.Anosov.Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F χ : M → ℝ} {η H G a : ℝ} {K : ℝ≥0} {φ : ℝ → ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Monotonicity in the exponent.
Compare two real weights at the same label. -/
theorem realWeight_mono (A : Flow M) (χ : M → ℝ) (a : ℝ) {ε δ : ℝ}
    (he : ε ≤ δ) (γ : ℝ → M) (x : ℝ) :
    realWeight A χ a ε γ x ≤ realWeight A χ a δ γ x := by
  by_cases hf : deficit A χ a (γ x) = ∞
  · simp [realWeight,weight,hf]
  simp only [realWeight,weight,hf,ite_false,ENNReal.toReal_ofReal (exp_pos _).le,
    Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right he ENNReal.toReal_nonneg

/-- Uniform integrals.
Use the largest admissible exponent for both integral bounds. -/
theorem reference_integrals {ν : Measure ℝ} {I : Set ℝ} {γ : ℝ → M}
    {ε₀ D : ℝ} (hε : 0 < ε₀) (hv : Visit χ) (hm : MeasurableSet I)
    (hγ : ContinuousOn γ I) (his : ∀ᵐ u ∂ν, u ∈ I)
    (hf : ∀ᵐ u ∂ν, deficit A χ a (γ u) ≠ ∞)
    (hw : ∀ ε ∈ Ioc 0 ε₀, Integrable (realWeight A χ a ε γ) ν ∧
      Integrable (fun u => realWeight A χ a ε γ u ^ 2) ν) :
    let w := referenceWeight A χ a I γ
    ∃ C > D, ∀ ε ∈ Ioc (0:ℝ) ε₀, Measurable (w ε) ∧ (∀ v, 1 ≤ w ε v) ∧
      Integrable (w ε) ν ∧ (∫ u, w ε u ∂ν) ≤ C ∧
      Integrable (fun u => w ε u ^ 2) ν ∧ (∫ u, w ε u ^ 2 ∂ν) ≤ C := by
  intro w
  let W := fun ε => realWeight A χ a ε γ
  have hw₀ : Integrable (W ε₀) ν ∧ Integrable (fun u => W ε₀ u ^ 2) ν :=
    hw ε₀ ⟨hε,le_rfl⟩
  let E := ∫ u, W ε₀ u ∂ν
  let E' := ∫ u, W ε₀ u ^ 2 ∂ν
  let C := max (D+1) (max E E')
  have hC : D < C := lt_of_lt_of_le (lt_add_one D) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  · intro ε he'
    have heq : w ε =ᵐ[ν] W ε := reference_ae his hf he'.1.le
    have heq' : (fun u => w ε u ^ 2) =ᵐ[ν] fun u => W ε u ^ 2 :=
      heq.mono fun _ he => congrArg (fun u : ℝ => u ^ 2) he
    obtain ⟨hiw,hiw'⟩ := hw ε he'
    refine ⟨hv.reference_measurable hm hγ,reference_one,
      hiw.congr heq.symm,?_,hiw'.congr heq'.symm,?_⟩
    · rw [integral_congr_ae heq]
      exact (integral_mono hiw hw₀.1 (realWeight_mono A χ a he'.2 γ)).trans
        ((le_max_left E E').trans (le_max_right _ _))
    rw [integral_congr_ae heq']
    have hu (u : ℝ) : W ε u ^ 2 ≤ W ε₀ u ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg (realWeight_mono A χ a he'.2 γ u) _
    exact (integral_mono hiw' hw₀.2 hu).trans
      ((le_max_right E E').trans (le_max_right _ _))

/-- Measured reference estimates.
Transfer the restrictions and box ratios to the normalized inner marginal. -/
theorem Cutoff.measured_reference (h : Cutoff K φ) (hχ : Visit χ)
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
    let G := visits A F χ φ
    let w := referenceWeight A G a (Icc x z) γ
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, Measurable (w ε) ∧ (∀ v, 1 ≤ w ε v) ∧
        Integrable (w ε) ν ∧ (∫ u, w ε u ∂ν) ≤ C ∧
        Integrable (fun u => w ε u ^ 2) ν ∧ (∫ u, w ε u ^ 2 ∂ν) ≤ C) ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ p, deficit A G a p ≠ ∞ → ∀ s : ℝ, 0 ≤ s →
        deficit A G a (A.act s p) ≠ ∞ ∧
        (weight A G a ε (A.act s p)).toReal / (weight A G a ε p).toReal ∈
          Icc (exp (-a*ε*s)) (exp (ε * total A (fun q => G q - a) s p))) ∧
      ∀ᵐ u ∂ν, u ∈ Icc x z ∧ deficit A G a (γ u) ≠ ∞ ∧
        ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ v ∈ labels U, ∀ s : ℝ, |s| ≤ T →
          let p := strong (outer_origin U) ((u,v),s)
          deficit A G a p ≠ ∞ ∧
            (weight A G a ε p).toReal / w ε u ∈ Icc (exp (-C*ε)) (exp (C*ε)) := by
  intro γ ν G w
  let R := B U hU
  let := R.first
  let := R.second
  let := R.finite
  have hi' := hi.trans (inner_labels U)
  have h₁ := assigned_positive R.horizontal hx hi Ioo_subset_Icc_self
  have h₂ := assigned_positive R.vertical hpq hj Ioo_subset_Icc_self
  obtain ⟨_,_,_,_,his,_,_,_⟩ := R.disk_marginals hi' (hj.trans (inner_labels U))
    measurableSet_Icc measurableSet_Icc h₁ h₂
  obtain ⟨_,ε₀,L,hε,hL,hw,hw'⟩ :=
    h.marginal_weights hχ B hp he hμ hη hF hh hn ha hm h₀ hU hy t hx hpq hi hj
  have hv := h.visit hχ A (hF.continuous hη)
  have hy' := inner_labels U hy
  obtain ⟨D,hD,hg⟩ := h.box_total hχ hη hF hh hy' t T hT
  have hγ : ContinuousOn γ (Icc x z) :=
    (continuous_strong (outer_origin U) (isCompact_closedBall _ _ : IsCompact (labels U))
      Subset.rfl hy' t).mono hi'
  have hf : ∀ᵐ u ∂ν, deficit A G a (γ u) ≠ ∞ := hw'.mono fun _ hu => hu.1
  obtain ⟨C,hC,he'⟩ := reference_integrals (D := D) (ν := ν) (A := A) (a := a) (χ := G) (γ := γ) hε hv measurableSet_Icc hγ his hf hw
  refine ⟨ε₀,C,hε,hD.trans_lt hC,he',?_,?_⟩
  · exact fun _ hε' _ hfin _ hs => hv.ratio ha.le hs hε'.1.le hfin
  filter_upwards [his,hf] with u hu hfin
  refine ⟨hu,hfin,?_⟩
  intro ε he' v hv' s hs p
  unfold w
  rw [reference_finite (A := A) (γ := γ) (a := a) (χ := G) hu hfin he'.1.le]
  exact weight_quotient (A := A) (χ := G) (x := p) (y := γ u) (a := a) (C := C)
    (fun r hr => (hg u (hi' hu) v hv' s hs r hr).trans hC.le)
    hfin he'.1.le

end Flows.Anosov.Visits
