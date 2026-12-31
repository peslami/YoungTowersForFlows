module

public import Flows.Framework.Cancellation.ReplacementTail

/-! # The two initial comparisons for the earlier returns -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} [IsFiniteMeasure π₀]
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
variable {G : Boxes.Data X Y} {b ρ σ A : ℝ} {k : ℕ}
    {q : Measure ((X × X) × (ℕ → ι))}

open EndpointBounds
variable {m : Measure (X × (ℕ → ι))}

/-- Initial comparison data.
Record the two ordered endpoint estimates and the geometric
tests on bands before projecting away the factor. -/
structure PairInput (G : Boxes.Data X Y) (D b β r ρ L γ₁ : ℝ)
    (m : Measure (X × (ℕ → ι))) (π₀ : Measure Ω)
    (p : Ω → (X × X) × (ℕ → ι)) (Λ : Ω → ℝ) : Prop where
  measurable : Measurable p
  factor : Measurable Λ
  lower : ∀ z, 1 ≤ Λ z
  tests : ∀ U : Set Ω, MeasurableSet U → ∀ E : ℝ, (∀ z ∈ U, Λ z ≤ E) →
    FullTests ((π₀.restrict U).map p) (V.ReachablePair G D b β r (D*ρ*E) 0)
  endpoints : ∀ S : Set Ω, ∀ j : Bool, ((π₀.restrict S).map p).map (pairEndpoint j) ≤
    ENNReal.ofReal L • m
  tail : ∀ E : ℝ, 1 ≤ E → (π₀.restrict {z | E ≤ Λ z}).map (pairEndpoint true ∘ p) ≤
    ENNReal.ofReal (L * E^(-2*γ₁)) • m

/-- Uniform input for the two witness pairs.
The same endpoint constant works at all scales and for
all weights in the prescribed family. -/
theorem pairInput_witness (hd : 0 ≤ D) :
    ∃ L : ℝ, 0 < L ∧ ∀ {G : Boxes.Data X Y} {Z : Set X} {weights : Set (X → ℝ≥0∞)}
      {α r ρ b β c γ₁ : ℝ} {σ : G.boxes → TripleMeasures X}
      (h : Geometry T.ν V.stableMeasure Z weights D α r G) (hZ : MeasurableSet Z)
      (hw : ∀ P : G.boxes, Witness T.B T.ν V.stableMeasure Z weights G P.val D c γ₁ b β r ρ (σ P))
      {w : X → ℝ≥0∞} [IsFiniteMeasure (T.ν.withDensity w)], Measurable w → w ∈ weights →
      0 ≤ ρ → ∀ j : Bool, V.PairInput G D b β r ρ L γ₁ (V.weightedBase w)
        (V.witnessMeasure h hZ hw w) (initialPair j) (initialFactor j) := by
  obtain ⟨K,hK,he⟩ := V.initial_endpoints
  refine ⟨max 1 D*K,by positivity,?_⟩
  intro G Z weights α r ρ b β c γ₁ σ h hZ hw w hfin hm hw' hρ j
  obtain ⟨h₀,h₁⟩ := he h hZ hw hm hw' j
  refine ⟨(measurable_initial j).1,(measurable_initial j).2,?_,
    fun S hs _ hl => V.initial_reachable h hZ hw hd hρ j hs hl,
    retained_endpoints j h₀ h₁,h₁⟩
  intro z
  cases j
  · exact z.1.2.2.2.property
  exact le_refl (1:ℝ)

omit [IsFiniteMeasure π₀] in
/-- Mass of retained comparisons.
The first endpoint alone bounds the mass of the restricted
measure, uniformly over the cutoff. -/
theorem input_mass [IsFiniteMeasure m]
    (h : V.PairInput G D b β r ρ L γ₁ m π₀ p Λ) (hl : 0 ≤ L) (S : Set Ω) :
    ((π₀.restrict S).map p).real univ ≤ L * m.real univ := by
  have he := h.endpoints S false univ
  rw [Measure.map_apply (measurable_pairEndpoint false) MeasurableSet.univ,preimage_univ,
    smul_apply,smul_eq_mul] at he
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top m _))
    he).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hl]
  rfl

end
end Flows.Framework.YoungStructure.Realization
