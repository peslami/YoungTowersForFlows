module

public import Flows.Anosov.Scales.ScalesAbsence
public import Flows.Anosov.Scales.ScalesSublevelDisplacements

/-! # The one-sided alternatives -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ] {δ : ℝ}

/-- Ordinary fixed-first displacements.
Keep one-sided estimates uniform over choices of initial sets. -/
def OrdinaryFirst (P : Parameters A) (μ : Measure M) :=
  ∀ U, ∀ hU : U ∈ P.s, ∀ x z p q c d : ℝ, x < z → p < q →
    Icc x z ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r → Icc p q ⊆ Icc c d →
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (∀ Z, OneEnd U (Icc x z) Z c d p q θ) ∧
      ∀ B : ∀ U ∈ P.s, MeasuredBox μ U, ∀ y ∈ Icc c d, ∀ t : ℝ,
      let X := fun w => (U.b w).1.1
      let γ := fun u => strong (outer_origin U) ((u,y),t)
      let ν := firstMarginal (B U hU).m (Icc x z) (Icc p q) (Icc x z)
      let σ := secondMarginal (B U hU).m (Icc x z) (Icc p q) (Icc p q)
      ∀ χ : M → ℝ, Visit χ → (∃ G, Framework.HolderControl χ 1 G) → tsupport χ ⊆ U.core →
      let Z := X '' tsupport χ
      IsCompact Z ∧ X '' {p | 0 < χ p} ⊆ Z ∧
        (Z ⊆ interior (Icc x z) → ∀ a > 0, a < (∫ p, χ p ∂μ)/3 →
        Shift.FixedFirst (A.coefficients U.b).time (Icc x z) (Icc c d) Z ν σ
          (fun ε => realWeight A χ a ε γ))

/-- Ordinary family.
Construct displacements from the interval bounds on each disk. -/
theorem ordinary_first (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (h : ∀ U ∈ P.s, ∀ I : Set ℝ, ∀ c d p q : ℝ,
      I ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r → Icc p q ⊆ Icc c d → p < q →
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ Z : Set ℝ, OneEnd U I Z c d p q η) :
    OrdinaryFirst P μ := by
  intro U hU x z p q c d hx hpq hi hj hJ
  obtain ⟨θ,hθ,h₁,ho⟩ := h U hU _ c d p q hi hj hJ hpq
  refine ⟨θ,hθ,h₁,ho,?_⟩
  rintro B y hy t X γ ν σ χ hχ ⟨G,hG⟩ hs Z
  obtain ⟨hc,_,hz⟩ := projected_support hs
  refine ⟨hc,hz,?_⟩
  intro hZ a ha hm
  exact (fixed_ordinary_displacements hχ hs B hp he hμ zero_lt_one hG ha hm hU
    (hj hy) t hx hpq hi hj hJ hZ hθ h₁ ho).2.2

variable [Measure.IsOpenPosMeasure μ]

/-- One-sided alternatives.
Choose the time direction and visit type before specifying the distinguished box. -/
theorem first_cases (hs : Exchanged P P')
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hm : Regime (∫ x, divergence v x ∂μ) δ)
    (hq : P.q * exp (2*δ) < 1) (hq' : P'.q * exp (2*δ) < 1)
    (hj : ¬ A.JointlyIntegrable) (hc : VerticalComparison P) (hc' : HorizontalComparison P)
    (ha : (∫ x, divergence v x ∂μ) < 0 ∨ NoWitness P v δ ∨
      NoWitness P' (reverse_reference v) δ) :
    OrdinaryFirst P' μ ∨ OrdinaryFirst P μ ∨
      ((∫ x, divergence v x ∂μ) < 0 ∧ δ = 0 ∧ CutoffFirst P μ v) := by
  by_cases hw : NoWitness P v δ
  · obtain ⟨ρ,C,hl,k,hk,ht⟩ := hw.identity hd hB hp he hμ hm hq hj hc
    refine .inl (ordinary_first (fun t => hp (-t)) (backward_ergodic he) hμ ?_)
    intro W hW I c d p q hi hj hJ hpq
    obtain ⟨U,hU,rfl⟩ := hs.2 W hW
    exact reversed_one_end (C U hU) (hl U hU) hk (ht U hU) hi hj hJ hpq
  rcases hm with ⟨hn,rfl⟩|⟨hz,hδ⟩
  · have hf := (test_alternative P v hd hq hB hp he hμ (.inl ⟨hn,rfl⟩)).resolve_left hw
    exact .inr (.inr ⟨hn,rfl,fixed_sublevel_displacements v hd hf hp he hμ hn⟩)
  have hb := (ha.resolve_left hz.not_lt).resolve_left hw
  have hz' : (∫ x, divergence (reverse_reference v) x ∂μ) = 0 := by
    rw [backward_mean v (reverse_reference v),hz,neg_zero]
  obtain ⟨ρ,C,hl,k,hk,ht⟩ := hb.identity hd (hs.measured hB) (fun t => hp (-t))
    (backward_ergodic he) hμ (.inr ⟨hz',hδ⟩) hq' (mt (joint_backward A).mp hj) (hs.vertical hc')
  refine .inr (.inl (ordinary_first hp he hμ ?_))
  intro U hU I c d p q hi hj hJ hpq
  have h' := hs.1 U hU
  exact forward_one_end (C _ h') (hl _ h') hk (ht _ h') hi hj hJ hpq

end Flows.Anosov.Scales
