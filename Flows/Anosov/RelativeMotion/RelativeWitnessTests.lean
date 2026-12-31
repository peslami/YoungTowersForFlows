module

public import Flows.Anosov.RelativeMotion.RelativeRigidity
public import Flows.Anosov.RelativeMotion.RelativeThrough
public import Flows.Anosov.Visits.PassageReference
public import Flows.Anosov.RelativeMotion.ScalesReverseJacobian

/-! # Recognition of witnesses in both directions -/

@[expose] public section
open Set Metric Filter Real MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Relative
open Visits Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {P : Parameters A} {δ : ℝ}

/-- Witness tests.
Relate the projected derivative to the test on any chosen reference arc. -/
def WitnessTests (P : Parameters A) (h : Reference A V) (δ : ℝ) :=
  ∃ σ > 0,
    (∀ U ∈ P.s, ∀ p ∈ U.core, ∃ R : TestArc P, R.U = U ∧ R.y = (U.b p).1.2 ∧
      (U.b p).1.1 ∈ interior R.I ∧ R.y ∈ interior R.J ∧ R.point (U.b p).1.1 = p ∧
      Icc R.a R.b ⊆ ball R.y σ) ∧
    ∀ R : TestArc P, Icc R.a R.b ⊆ ball R.y σ → ∀ x ∈ R.I,
      ∃ T : Chain A,
      let L := T.linearPart R.U (R.W x) x R.y
      let J := fun i : ℕ => h.jac i (R.point x)
      let F := Visits.signed (divergence h) δ true
      (R.ForwardWitness h δ x ↔ improper A F (R.point x) ≠ ∞ ∧ R.detected x L) ∧
      (improper A F (R.point x) ≠ ∞ →
        (∃ C > 0, ∀ i : ℕ, J i ≤ C * exp (δ*i)) ∧
        Summable (fun i => P.q^i * J i) ∧
        PowerLimit (Icc R.a R.b) P.α
          (fun v z t => project (R.W x) R.a R.b ((A.coefficients R.U.b).time x (x+v)) z t / v)
          (project (R.W x) R.a R.b L))

/-- Forward criterion.
Apply regularity of divergence to the witness chain. -/
theorem witness_tests (P : Parameters A) (h : Reference A V)
    (hd : ∀ b : Flow.Chart M, Flow.Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hδ : 0 ≤ δ) (hq : P.q * exp (2*δ) < 1) : WitnessTests P h δ := by
  obtain ⟨ha,hc⟩ := divergence_regular h hd
  obtain ⟨σ,hσ,hs⟩ := P.witness_chain h ha hc.continuous
  refine ⟨σ,hσ,fun U hU p hp => P.through hU hp hσ,?_⟩
  intro R hr x hx
  obtain ⟨T,ht,he⟩ := hs R hr x hx
  refine ⟨T,?_⟩
  intro L J F
  constructor
  · exact ⟨fun hw => ⟨hw.2.1,(he δ hδ hq hw.2.1).mp hw⟩,
      fun hw => (he δ hδ hq hw.1).mpr hw.2⟩
  intro hi
  obtain ⟨hg,hg'⟩ := jac_growth h ha hc.continuous hi
  have hj := hg' P.q ⟨P.positive.le,discount_le hδ hq⟩
  exact ⟨hg,hj,ht hj⟩

/-- For Definition 13.4. Both orientations of time.
Choose one reference volume for the two tests. -/
theorem oriented_tests (ho : A.Oriented) :
    ∃ (V : Volume M) (h : Reference A V) (g : Reference A.backward V),
      SmoothVolume.Smooth V ∧
      (∀ b : Flow.Chart M, Flow.Normal.Smooth b →
        ContDiffOn ℝ 2 (chartDensity V b) b.target) ∧
      (∀ p, divergence g p = -divergence h p) ∧
      ∀ (P : Parameters A) (Q : Parameters A.backward),
      ∀ δ ≥ 0, P.q * exp (2*δ) < 1 → Q.q * exp (2*δ) < 1 →
      WitnessTests P h δ ∧ WitnessTests Q g δ ∧
      ∀ [MeasurableSpace M] (μ : Measure M) (R : TestArc Q) (x : ℝ),
        BackwardWitness μ h g R δ x ↔ (∫ p, divergence h p ∂μ) = 0 ∧ R.ForwardWitness g δ x := by
  obtain ⟨V,h,hs,hd,_⟩ := preferred_reference ho
  let g := Scales.reverse_reference h
  refine ⟨V,h,g,hs,hd,fun p => congrFun (backward_divergence h g) p,?_⟩
  exact fun P Q δ hδ hp hq =>
    ⟨witness_tests P h hd hδ hp,witness_tests Q g hd hδ hq,fun _ _ _ => Iff.rfl⟩

end Flows.Anosov.Relative
