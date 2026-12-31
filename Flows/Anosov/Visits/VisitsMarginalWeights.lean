module

public import Flows.Anosov.Visits.VisitsBoxWeights

/-! # Real weights for the marginal -/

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

/-- Comparison of real square integrals.
Retain the mass of the assigned interval in the estimate. -/
theorem transfer_square {ν ξ : Measure ℝ} {I D : Set ℝ} {w : ℝ → ℝ}
    {B C L x : ℝ} (hB : 0 < B) (hL : 0 < L)
    (hu : ξ ≤ ENNReal.ofReal B • ν.restrict I) (hl : ν.real D ≤ C * ξ.real D)
    (hi : IntegrableOn (fun u => w u ^ 2) I ν) (hd : D ⊆ I)
    (hw : (∫ u in D, w u ^ 2 ∂ν) ≤ L * w x ^ 2 * ν.real D) :
    (∫ u in D, w u ^ 2 ∂ξ) ≤ B*C*L * w x ^ 2 * ξ.real D := by
  have hm : ξ.restrict D ≤ ENNReal.ofReal B • ν.restrict D := by
    have h := Measure.restrict_mono Subset.rfl hu (s := D)
    rwa [Measure.restrict_smul,Measure.restrict_restrict_of_subset hd] at h
  have hg := integral_mono_measure hm (ae_of_all _ fun u => sq_nonneg (w u))
    ((hi.mono_set hd).smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal hB.le,smul_eq_mul] at hg
  exact hg.trans ((mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_left hl (by positivity))) hB.le).trans_eq (by ring))

/-- Marginal weights.
Transfer the integrability and interval bounds to the first marginal. -/
theorem Cutoff.marginal_weights (h : Cutoff K φ) (hχ : Visit χ)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hh : Framework.HolderControl χ η G)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3)
    (h₀ : φ 0 = 0 ∨ φ = fun _ => 1)
    (hU : U ∈ P.s) {y : ℝ} (hy : y ∈ ball (0:ℝ) U.r) (t : ℝ)
    {x z p q : ℝ} (hx : x < z) (hpq : p < q)
    (hi : Icc x z ⊆ ball (0:ℝ) U.r) (hj : Icc p q ⊆ ball (0:ℝ) U.r) :
    let γ := fun u => strong (outer_origin U) ((u,y),t)
    let ν := firstMarginal (B U hU).m (Icc x z) (Icc p q) (Icc x z)
    let w := fun ε => realWeight A (visits A F χ φ) a ε γ
    ν univ = 1 ∧
    ∃ ε₀ L : ℝ, 0 < ε₀ ∧ 0 < L ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, Integrable (w ε) ν ∧ Integrable (fun u => w ε u ^ 2) ν) ∧
      ∀ᵐ u ∂ν, deficit A (visits A F χ φ) a (γ u) ≠ ∞ ∧
        ∀ ε ∈ Ioc (0:ℝ) ε₀, 1 ≤ w ε u ∧
          ∀ i j : ℝ, i < j → Icc i j ⊆ Icc x z →
          ∀ D : Set ℝ, Ioo i j ⊆ D → D ⊆ Icc i j → MeasurableSet D → u ∈ D →
            (∫ v in D, w ε v ^ 2 ∂ν) ≤ L * w ε u ^ 2 * ν.real D := by
  intro γ ν w
  let R := B U hU
  let := R.first
  let := R.second
  let := R.finite
  have h₁ := assigned_positive R.horizontal hx hi Ioo_subset_Icc_self
  have h₂ := assigned_positive R.vertical hpq hj Ioo_subset_Icc_self
  obtain ⟨hν,hu,hl⟩ := R.first_bounds (hi.trans (inner_labels U)) (hj.trans (inner_labels U))
    measurableSet_Icc measurableSet_Icc h₁ h₂
  obtain ⟨ε₀,L,hε,hL,hg,hg'⟩ := h.reference_weights hχ B hp he hμ hη hF hh hn ha hm h₀ hU hy t
  let K := R.C/R.c/R.ν.real (Icc x z)
  let W := R.C/R.c * R.ν.real (Icc x z)
  have hk : 0 < K := div_pos (div_pos R.density.upper R.density.lower) h₁
  have hW : 0 < W := mul_pos (div_pos R.density.upper R.density.lower) h₁
  have hs := hi.trans ball_subset_closedBall
  refine ⟨hν,ε₀,K*W*L,hε,by positivity,?_,?_⟩
  · intro ε he'
    obtain ⟨h₃,h₄⟩ := hg ε he'
    exact ⟨((h₃.mono_set hs).smul_measure ENNReal.ofReal_ne_top).mono_measure hu,
      ((h₄.mono_set hs).smul_measure ENNReal.ofReal_ne_top).mono_measure hu⟩
  apply ae_mono hu
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hg'] with u hu'
  refine ⟨hu'.1,?_⟩
  intro ε he'
  obtain ⟨hf,hw⟩ := hu'.2 ε he'
  refine ⟨hf,?_⟩
  intro i j hij hij' D hD hD' hM hd
  have hb := hD'.trans hij'
  exact transfer_square hk hL hu (hl D hb hM) ((hg ε he').2.mono_set hs) hb
    (hw i j hij (hij'.trans hi) D hD hD' hM hd)

end Flows.Anosov.Visits
