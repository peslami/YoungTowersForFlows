module

public import Flows.Anosov.Records.RecordsBothImages

/-! # Displacements at a fixed scale -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Records

/-- Ordered displacement.
Control the multiplier, the label displacement and every stable interval. -/
def Movement (τ : ℝ → ℝ → ℝ → ℝ → ℝ) (Jplus : Set ℝ) (η C d l v M : ℝ) :=
  d*M ≤ C ∧ |l-v| ≤ C*(d*M)^η ∧
    ∀ y ∈ Jplus, ∀ z ∈ Jplus, |τ l v y z| ≤ C*d*M*|y-z|^η

/-- Joint displacement measure.
Insert each initial label before integrating against the weighted measure. -/
def displacementJoint (ν : Measure ℝ) (Z : Set ℝ) (w : ℝ → ℝ)
    (S : ℝ → Measure (ℝ × ℝ × ℝ)) : Measure (ℝ × ℝ × ℝ × ℝ) :=
  (initialWeight ν w Z).bind fun u => (S u).map (Prod.mk u)

/-- Displacement conditions at one scale.
Use the same measures on triples for every admissible weight. -/
structure AtScale (τ : ℝ → ℝ → ℝ → ℝ → ℝ) (I Jplus Z : Set ℝ)
    (ν σ : Measure ℝ) (w : ℝ → ℝ → ℝ) (η κ ε₀ c C d : ℝ)
    (S : ℝ → Measure (ℝ × ℝ × ℝ)) : Prop where
  measurable : Measurable S
  triples : ∀ᵐ u ∂ν.restrict Z, S u univ = 1 ∧
    ∀ᵐ p ∂S u, p.1 ∈ I ∧ p.2.1 ∈ I ∧ 1 ≤ p.2.2
  circuit : ∀ᵐ u ∂ν.restrict Z,
    let R := (S u).prod (σ.prod σ)
    let f := fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => τ p.1.1 p.1.2.1 p.2.1 p.2.2
    (∀ᵐ p ∂R, |f p| ≤ C*d) ∧ c*d^2 ≤ ∫ p, f p ^ 2 ∂R
  movements : ∀ᵐ u ∂ν.restrict Z, ∀ᵐ p ∂S u,
    Movement τ Jplus η C d u p.1 p.2.2 ∧ Movement τ Jplus η C d p.1 p.2.1 1
  images : ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ E ⊆ I, MeasurableSet E → ∀ m : ℝ, 1 ≤ m →
    let μ := displacementJoint ν Z (w ε) S
    ImageBound (firstImage μ) E m κ C (∫ x in E, w ε x ∂ν) ∧
    ImageBound (secondImage μ) E m κ C (∫ x in E, w ε x ∂ν)

/-- Uniform displacement estimates.
Choose the constants before the dyadic scale. -/
def Displacements (τ : ℝ → ℝ → ℝ → ℝ → ℝ) (I Jplus Z : Set ℝ)
    (ν σ : Measure ℝ) (w : ℝ → ℝ → ℝ) :=
  ∃ η κ ε₀ d₀ c C : ℝ, 0 < η ∧ 0 < κ ∧ 0 < ε₀ ∧ 0 < d₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ d ∈ Ioc (0:ℝ) d₀, (∃ n : ℕ, d = (1/2 : ℝ)^n) →
      ∃ S, AtScale τ I Jplus Z ν σ w η κ ε₀ c C d S

/-- Stopping measure.
Identify the joint measure when using all stopping intervals. -/
theorem displacementJoint_stopping {J : Type} {ν : Measure ℝ} {ι : J → Type}
    (D : ∀ j, Stopping ν (ι j)) (M : J → ℝ) (label : ℝ → J) (Z : Set ℝ) (w : ℝ → ℝ) :
    displacementJoint ν Z w (fun u => (D (label u)).triples (M (label u))) =
      joint D M label (initialWeight ν w Z) := rfl

end Flows.Anosov.Visits
