module

public import Flows.Anosov.Visits.VisitsTransferNormalized

/-! # Deficit estimates on the inner rectangle -/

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

/-- For Lemma 12.4. Inner marginal interval estimate.
Transfer the reference bound to the normalized first marginal. -/
theorem Cutoff.inner_deficit (h : Cutoff K φ) (hχ : Visit χ)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hh : Framework.HolderControl χ η G)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3)
    (h₀ : φ 0 = 0 ∨ φ = fun _ => 1)
    (hU : U ∈ P.s) {y : ℝ} (hy : y ∈ labels U) (t : ℝ)
    {x z p q : ℝ} (hx : x < z) (hpq : p < q)
    (hi : Icc x z ⊆ ball (0:ℝ) U.r) (hj : Icc p q ⊆ ball (0:ℝ) U.r) :
    let G := visits A F χ φ
    let D := deficit A G a
    let γ := fun u => strong (outer_origin U) ((u,y),t)
    let ν := firstMarginal (B U hU).m (Icc x z) (Icc p q) (Icc x z)
    ν univ = 1 ∧
    GlobalTail A μ G a ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Chart M) (u v : ℝ × ℝ) (s : ℝ),
      A.Adapted b → Plante.ShortLift A b u v s → v.1 = u.1 →
        let p := b.symm (u,s)
        let q := b.symm (v,A.advance b u v s)
        (D p = ∞ ∧ D q = ∞) ∨
          (D p ≠ ∞ ∧ D q ≠ ∞ ∧ |(D p).toReal - (D q).toReal| ≤ C)) ∧
    ∃ ε₀ L : ℝ, 0 < ε₀ ∧ 0 < L ∧ ∀ ε ∈ Ioc (0:ℝ) ε₀,
      ∀ i j : ℝ, i < j → Icc i j ⊆ Icc x z →
      ∀ Q : Set ℝ, Ioo i j ⊆ Q → Q ⊆ Icc i j → MeasurableSet Q →
        (∫⁻ u, weight A G a ε (γ u) ^ 2 ∂((ν Q)⁻¹ • ν.restrict Q)) ≤
          (⨅ u : Q, weight A G a ε (γ u) ^ 2) * ENNReal.ofReal L := by
  intro G D γ ν
  obtain ⟨hglobal,hstable,ε₀,L,hε,hL,hg⟩ :=
    h.measured_deficit hχ B hp he hμ hη hF hh hn ha hm h₀ hU hy t
  let R := B U hU
  let := R.first
  let := R.second
  let := R.finite
  have h₁ := assigned_positive R.horizontal hx hi Ioo_subset_Icc_self
  have h₂ := assigned_positive R.vertical hpq hj Ioo_subset_Icc_self
  obtain ⟨hν,hu,hl⟩ := R.first_bounds (hi.trans (inner_labels U)) (hj.trans (inner_labels U))
    measurableSet_Icc measurableSet_Icc h₁ h₂
  let K := R.C/R.c/R.ν.real (Icc x z)
  let W := R.C/R.c * R.ν.real (Icc x z)
  have hk : 0 < K := div_pos (div_pos R.density.upper R.density.lower) h₁
  have hW : 0 < W := mul_pos (div_pos R.density.upper R.density.lower) h₁
  have : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  refine ⟨hν,hglobal,hstable,ε₀,K*W*L,hε,by positivity,?_⟩
  intro ε he' i j hij hij' Q hQ hQ' hM
  have hb := hQ'.trans hij'
  have hr := assigned_positive R.horizontal hij (hij'.trans hi) hQ
  refine (transfer_normalized hk hW hu (hl Q hb hM) hb hr
    (fun u => weight A G a ε (γ u) ^ 2)).trans ?_
  refine (mul_le_mul_right (hg ε he' i j hij (hij'.trans hi) Q hQ hQ' hM)
    (ENNReal.ofReal (K*W))).trans_eq ?_
  rw [ENNReal.ofReal_mul (show 0 ≤ K*W by positivity)]
  ac_rfl

end Flows.Anosov.Visits
