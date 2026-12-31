import Flows.Framework.Mixing.TheoremA
import Flows.Anosov.Characterization.TheoremB
import Flows.Billiards3D.Results

/-! # Young towers for flows and exponential mixing

The four statements below use the definitions of their respective components.
Each proof invokes the corresponding theorem directly. In A and C the two
Hölder exponents are independent. In D the constants precede the exponent
of the final observable. C and D use the collision-map mixing theorem for finite-horizon tables.
-/

open Set MeasureTheory
open Flows.Framework
noncomputable section
namespace Flows.Main

/-- Uniform correlation bound. The product in the correlation
integral uses the observables in the displayed order, also over ℂ. -/
theorem correlation_bound {M 𝕜 : Type*} [MetricSpace M] [MeasurableSpace M] [RCLike 𝕜]
    (ψ : BorelFlow M) (μ : Measure M) (a b P d : ℝ) :
    CorrelationRate ψ μ 𝕜 a b P d ↔
      ∀ (f g : M → 𝕜) (K L : ℝ), HolderControl f a K → HolderControl g b L →
        ∀ t : ℝ, 0 ≤ t →
          ‖(∫ x, f x * g (ψ.act t x) ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)‖ ≤
            P * Real.exp (-d*t) * K * L := Iff.rfl

section Towers
universe v u
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y : Type*} {ι : Type v} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
variable {Z : Set X} {C c γ D β α : ℝ} (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H C c γ D β α)
    (ht : T.ExponentialTail)
include hD ht

/-- Theorem A (Landing, mixing and unstable plaques).
The visit family satisfies (F5) and (F6). The exponential tail is measured
in elapsed time. For fixed landing data the variation bound affects only
the prefactor. The plaque estimate holds for every past. -/
theorem theoremA :
    (∀ σ : SignedMeasure M, Lands.{u} T σ → Equidistributes ψ V.phaseMeasure σ) ∧
    (∀ σ : SignedMeasure M, Equidistributes ψ V.phaseMeasure σ → Lands.{v} T σ) ∧
    (∀ K A a b η R : ℝ,
      ∃ s : ℝ, 0 < s ∧ ∀ W : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ σ : SignedMeasure M,
        LandsWith.{u} T σ K A a b η R → σ.totalVariation.real univ ≤ W →
        ∀ L g, FlowTest ψ L g → ∀ t : ℝ, 0 ≤ t →
          |signedTest σ (g ∘ ψ.act t) - σ univ * (∫ x, g x ∂V.phaseMeasure)| ≤
            B * L * Real.exp (-s*t)) ∧
    (∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
      ∃ P d : ℝ, 0 < P ∧ 0 < d ∧
        CorrelationRate ψ V.phaseMeasure ℝ a b P d ∧
        CorrelationRate ψ V.phaseMeasure ℂ a b (4*P) d) ∧
    (∀ a : ℝ, 0 < a → a ≤ 1 → ∃ P d : ℝ, 0 < P ∧ 0 < d ∧
      ∀ (y : Y) (F : X → ℝ) (N : ℝ), 0 ≤ N → (∀ x, |F x| ≤ N) →
        (∀ x z, |F x - F z| ≤ N * dist x z ^ a) →
        ∀ L g, FlowTest ψ L g → ∀ t : ℝ, 0 ≤ t →
          |(∫ x, F x * g (ψ.act t (T.u (x,y))) ∂T.ν) -
            (∫ x, F x ∂T.ν) * (∫ p, g p ∂V.phaseMeasure)| ≤ P * L * Real.exp (-d*t) * N) :=
  V.theoremA H hD ht

end Towers

section AnosovFlows
open Flows.Anosov
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M] [BorelSpace M]

/-- Theorem B (Transitive Anosov flows in dimension three).
The generator is C³. The equilibrium measure is unique for each Hölder
potential. Topological mixing, failure of joint integrability, a nonclosing
small circuit and exponential mixing of all equilibrium measures are equivalent. -/
theorem theoremB (g : Generated M) (ht : g.flow.Transitive) :
    (∀ (φ : M → ℝ) (α K : ℝ), α ∈ Ioc (0:ℝ) 1 → HolderControl φ α K →
      ∃! μ : Measure M, g.flow.Equilibrium φ μ) ∧
    (g.flow.TopMixing ↔ ¬ g.flow.JointlyIntegrable) ∧
    (¬ g.flow.JointlyIntegrable ↔ g.flow.SmallCircuit) ∧
    (g.flow.SmallCircuit ↔ ∀ (φ : M → ℝ) (μ : Measure M), g.flow.Equilibrium φ μ →
      g.flow.ExponentialMixing μ ℝ ∧ g.flow.ExponentialMixing μ ℂ) :=
  g.theoremB ht

end AnosovFlows

section Billiards
open _root_.Billiard3D Flows.Billiards3D.Motion Flows.Billiards3D.Front
open Filter
open scoped Topology
variable {T : Table}

/-- Qualitative mixing on the collision section.
The sets are periodic in position. The collision measure has mass one
on a fundamental cell. No rate occurs in this limit. -/
theorem collision_mixing :
    T.Mixing ↔ ∀ A B : Set (E3 × E3), MeasurableSet A → MeasurableSet B →
      IsPeriodic A → IsPeriodic B →
      Tendsto (fun n : ℕ => T.mu (A ∩ (T.F^[n]) ⁻¹' B)) atTop (𝓝 (T.mu A * T.mu B)) :=
  Iff.rfl

/-- Theorem C (Normalized flow volume).
Finite horizon implies exponential decay of correlations for the flow.
The proof first derives qualitative mixing of the collision map. -/
theorem theoremC (hT : T.FiniteHorizon)
    (a b : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ CorrelationRate (flow hT) (vol hT) ℝ a b P d ∧
      CorrelationRate (flow hT) (vol hT) ℂ a b (4*P) d :=
  Flows.Billiards3D.Section.volume_mixing hT a b ha ha' hb hb'

/-- Theorem D (Individual wave fronts).
The estimate includes each ready initial front and each heir. The factor
in the bound is one plus the weighted boundary length of that front. -/
theorem theoremD (hT : T.FiniteHorizon) :
    (∀ γ : ℝ, 0 < γ → γ < 1/2 → ∃ h : ℝ, ∃ P : Params, P.γ = γ ∧ FrontClass T P h) ∧
    ∀ (P : Params) (h : ℝ), FrontClass T P h → ∀ K : ℝ,
      ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ α : ℝ, 0 < α → α ≤ 1 →
        FrontRate hT P ℝ K α B (α*c/2) ∧ FrontRate hT P ℂ K α (4*B) (α*c/2) :=
  Flows.Billiards3D.Front.theoremD hT

end Billiards
end Flows.Main
