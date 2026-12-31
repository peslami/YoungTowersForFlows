module

public import Flows.Anosov.Records.ScalesMarkedCover

/-! # Choosing the direction while retaining the central disk -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ] {L r : ℝ}

/-- Direction with displacements.
Record the displacement alternative and the widths of the boxes. -/
def MarkedDirectional (μ : Measure M) (v : Reference A V) (L r : ℝ) (ρ : Chart M → ℝ) (p : M) :=
  ∃ P : Parameters A, AtlasData P μ L ∧ Marked P L p ∧ (∀ U ∈ P.s, 2*U.r < ρ U.b) ∧
    ((∀ B : ∀ U ∈ P.s, MeasuredBox μ U, OrdinaryDisplacements P B) ∨
     ∃ δ < r, Regime (∫ x, divergence v x ∂μ) δ ∧
       ∀ B : ∀ U ∈ P.s, MeasuredBox μ U, CutoffDisplacements v δ L P B)

/-- Nonpositive divergence.
Choose the appropriate displacement estimate when the mean is nonpositive. -/
theorem marked_nonpositive (d : AtlasData P μ L) {p : M} (hmk : Marked P L p) (ρ ρ' : Chart M → ℝ)
    (hs : ∀ U ∈ P.s, 2*U.r < ρ U.b ∧ 2*U.r < ρ' (reverseBox U.b))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hm : (∫ x, divergence v x ∂μ) ≤ 0) (hr : 0 < r) (hj : ¬ A.JointlyIntegrable) :
    MarkedDirectional μ v L r ρ p ∨
    ∃ P' : Parameters A.backward, AtlasData P' μ L ∧ Marked P' L p ∧ (∀ U ∈ P'.s, 2*U.r < ρ' U.b) ∧
      ∀ B : ∀ U ∈ P'.s, MeasuredBox μ U, OrdinaryDisplacements P' B := by
  obtain ⟨η,he₀,he₁,hD⟩ := d.regular
  obtain ⟨P',h⟩ := exchange_parameters (P := P) he₀ he₁ hD
  obtain ⟨δ,hδ,hm',ho|hc⟩ := displacement_cases h d.narrow d.measured hp he hμ v hd hm hr hj
    d.vertical d.horizontal
  · refine .inr ⟨P',d.reverse h,hmk.reverse h,?_,ho⟩
    intro W hW
    obtain ⟨U,hU,rfl⟩ := h.2 W hW
    exact (hs U hU).2
  exact .inl ⟨P,d,hmk,fun U hU => (hs U hU).1,hc.imp_right (fun hh => ⟨δ,hδ,hm',hh⟩)⟩

/-- Direction of time.
Reverse the flow if required by the sign of the mean or by rigidity. -/
theorem marked_directional (d : AtlasData P μ L) {p : M} (hmk : Marked P L p) (ρ ρ' : Chart M → ℝ)
    (hs : ∀ U ∈ P.s, 2*U.r < ρ U.b ∧ 2*U.r < ρ' (reverseBox U.b) ∧
      2*U.r < ρ (reverseBox (reverseBox U.b)))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hr : 0 < r) (hj : ¬ A.JointlyIntegrable) :
    MarkedDirectional μ v L r ρ p ∨ MarkedDirectional μ (reverse_reference v) L r ρ' p := by
  rcases mean_direction v μ with hm|hm
  · refine (marked_nonpositive d hmk ρ ρ' (fun U hU => ⟨(hs U hU).1,(hs U hU).2.1⟩)
      hp he hμ v hd hm hr hj).imp_right ?_
    rintro ⟨P',d',hm',hs',ho⟩
    exact ⟨P',d',hm',hs',.inl ho⟩
  obtain ⟨η,he₀,he₁,hD⟩ := d.regular
  obtain ⟨P',h⟩ := exchange_parameters (P := P) he₀ he₁ hD
  have hs' (W) (hW : W ∈ P'.s) : 2*W.r < ρ' W.b ∧ 2*W.r < ρ (reverseBox W.b) := by
    obtain ⟨U,hU,rfl⟩ := h.2 W hW
    exact (hs U hU).2
  rcases marked_nonpositive (d.reverse h) (hmk.reverse h) ρ' ρ hs' (fun t => hp (-t)) (backward_ergodic he)
    hμ (reverse_reference v) hd hm.le hr (mt (joint_backward A).mp hj) with hc|ho
  · exact .inr hc
  rw [twice_backward] at ho
  obtain ⟨Q,hQ,hmark,hQ',ho⟩ := ho
  exact .inl ⟨Q,hQ,hmark,hQ',.inl ho⟩

end Flows.Anosov.Scales
