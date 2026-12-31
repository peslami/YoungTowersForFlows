module

public import Flows.Anosov.RelativeMotion.RelativeSRBTransport
public import Flows.Anosov.RelativeMotion.RelativeInnerStop

/-! # Local domination of the circuit by transverse measure -/

@[expose] public section
open Set Metric Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
open Passage Visits Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {h : Reference A V}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {δ : ℝ}
    {ν : Measure M}

/-- Local domination.
Require a single bound on sufficiently small rectangles. -/
def Dominated (P : Parameters A) (m : ∀ U, U ∈ P.s → Measure (ℝ × ℝ)) (ε L : ℝ) :=
  ∀ U, ∀ hU : U ∈ P.s, ∀ a b c d : ℝ, a < b → c < d →
    b-a < ε → d-c < ε → Icc a b ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r →
    |(A.coefficients U.b).time a b c d| ≤ L * (m U hU).real (Icc a b ×ˢ Icc c d)

/-- Domination without a witness.
Stop at a uniform positive width and apply the terminal comparison. -/
theorem Parameters.dominated (P : Parameters A) (h : Reference A V)
    (hd : ∀ b : Flow.Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hq : P.q ≤ exp (-δ))
    (hB : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (hn : (∫ p, Visits.signed (divergence h) δ true p ∂μ) < 0)
    {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ R : TestArc P, R.s = 0 → Icc R.a R.b ⊆ ball R.y ε →
      ∀ x, ¬ R.ForwardWitness h δ x)
    (m : ∀ U, U ∈ P.s → Measure (ℝ × ℝ))
    (hm : ∀ U, ∀ hU : U ∈ P.s, InBox ν U.b (m U hU))
    (hv : ∀ t, MeasurePreserving (A.act t) ν ν)
    (hs : SRBLower P m) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ Dominated P m η K := by
  obtain ⟨L,hL,hf⟩ := P.rectangle_time h hd hq hB hp he hμ hn hε hw
  obtain ⟨η,l,hη,hl,ht⟩ := P.inner_stop
  obtain ⟨C,hC,hc⟩ := hs l hl
  refine ⟨η,L*C,hη,mul_pos hL hC,?_⟩
  intro U hU a b c d hab hcd hi hj hI hJ
  obtain ⟨n,S,R,hS,ha,hb,hr,h₁,h₂⟩ := ht U hU a b c d hab hcd hi hj hI hJ
  let Q : Band P n l := ⟨U,R,S,hS,a,b,c,d,hab,hcd,ha,hb.ge,hI,hJ,hr⟩
  have ho : OrdConnected R.J := hb.symm ▸ ordConnected_Icc
  exact stopped_time Q ho h₁ h₂ hm hv hL.le hf hc

end Flows.Anosov.Relative
