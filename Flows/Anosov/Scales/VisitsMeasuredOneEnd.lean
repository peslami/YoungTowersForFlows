module

public import Flows.Anosov.Scales.VisitsOneEndDisplacements
public import Flows.Anosov.Visits.VisitsDiskMarginals
public import Flows.Anosov.Visits.VisitsMarginalWeights

/-! # One-sided displacements on the inner rectangle -/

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

/-- Construction on the measured rectangle.
Use the normalized marginals and the interval square bound. -/
theorem Cutoff.fixed_one_end (h : Cutoff K φ) (hχ : Visit χ)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hh : Framework.HolderControl χ η G)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3)
    (h₀ : φ 0 = 0 ∨ φ = fun _ => 1)
    (hU : U ∈ P.s) {y : ℝ} (hy : y ∈ ball (0:ℝ) U.r) (t : ℝ)
    {x z p q : ℝ} (hx : x < z) (hpq : p < q)
    (hi : Icc x z ⊆ ball (0:ℝ) U.r)
    {c d θ : ℝ} (hj : Icc c d ⊆ ball (0:ℝ) U.r) (hJ : Icc p q ⊆ Icc c d)
    {Z : Set ℝ} (hz : IsCompact Z) (hZ : Z ⊆ interior (Icc x z))
    (hθ : 0 < θ) (h₁ : θ ≤ 1) (ho : OneEnd U (Icc x z) Z c d p q θ) :
    let γ := fun u => strong (outer_origin U) ((u,y),t)
    let ν := firstMarginal (B U hU).m (Icc x z) (Icc p q) (Icc x z)
    let σ := secondMarginal (B U hU).m (Icc x z) (Icc p q) (Icc p q)
    let w := fun ε => realWeight A (visits A F χ φ) a ε γ
    Shift.FixedFirst (A.coefficients U.b).time (Icc x z) (Icc c d) Z ν σ w := by
  intro γ ν σ w
  let R := B U hU
  let := R.first
  let := R.second
  let := R.finite
  have hf : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hj' := hJ.trans hj
  have hν := assigned_positive R.horizontal hx hi Ioo_subset_Icc_self
  have hσ := assigned_positive R.vertical hpq hj' Ioo_subset_Icc_self
  obtain ⟨_,hs,_,hJ',_,_,hb,hb'⟩ := R.disk_marginals (hi.trans (inner_labels U))
    (hj'.trans (inner_labels U)) measurableSet_Icc measurableSet_Icc hν hσ
  obtain ⟨_,ε₀,L,hε,hL,hw,hw'⟩ :=
    h.marginal_weights hχ B hp he hμ hη hF hh hn ha hm h₀ hU hy t hx hpq hi hj'
  apply fixed_one_end_displacements ho hθ h₁ hi ordConnected_Icc hz hZ hj hJ hpq hb hs hJ' hb' hε hL.le
  intro ε he'
  refine ⟨(hw ε he').1,(hw ε he').2,?_,?_⟩
  · filter_upwards [hw'] with u hu
    exact zero_lt_one.trans_le (hu.2 ε he').1
  filter_upwards [hw'] with u hu
  intro i j hij hsub hu'
  exact (hu.2 ε he').2 i j hij hsub (Icc i j) Ioo_subset_Icc_self Subset.rfl measurableSet_Icc hu'

/-- Displacements.
Restrict the construction to sufficiently small dyadic scales. -/
theorem Cutoff.measured_one_end (h : Cutoff K φ) (hχ : Visit χ)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hh : Framework.HolderControl χ η G)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3)
    (h₀ : φ 0 = 0 ∨ φ = fun _ => 1)
    (hU : U ∈ P.s) {y : ℝ} (hy : y ∈ ball (0:ℝ) U.r) (t : ℝ)
    {x z p q : ℝ} (hx : x < z) (hpq : p < q)
    (hi : Icc x z ⊆ ball (0:ℝ) U.r)
    {c d θ : ℝ} (hj : Icc c d ⊆ ball (0:ℝ) U.r) (hJ : Icc p q ⊆ Icc c d)
    {Z : Set ℝ} (hz : IsCompact Z) (hZ : Z ⊆ interior (Icc x z))
    (hθ : 0 < θ) (h₁ : θ ≤ 1) (ho : OneEnd U (Icc x z) Z c d p q θ) :
    let γ := fun u => strong (outer_origin U) ((u,y),t)
    let ν := firstMarginal (B U hU).m (Icc x z) (Icc p q) (Icc x z)
    let σ := secondMarginal (B U hU).m (Icc x z) (Icc p q) (Icc p q)
    let w := fun ε => realWeight A (visits A F χ φ) a ε γ
    Displacements (A.coefficients U.b).time (Icc x z) (Icc c d) Z ν σ w :=
  (Cutoff.fixed_one_end h hχ B hp he hμ hη hF hh hn ha hm h₀ hU hy t
    hx hpq hi hj hJ hz hZ hθ h₁ ho).displacements

end Flows.Anosov.Visits
