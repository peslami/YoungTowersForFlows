module

public import Flows.Framework.Cancellation.SeparationSum

/-! # Initial geometric estimates for the two witness pairs -/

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
open Boxes ProbabilityTheory
variable {D : Boxes.Data X Y} {Z : Set X} {W : Set (X → ℝ≥0∞)}
    {C α β b r : ℝ}
open EndpointBounds
variable {c γ ρ L : ℝ} {w : X → ℝ≥0∞}
    {σ : D.boxes → TripleMeasures X}
    (hg : Geometry T.ν V.stableMeasure Z W C α r D) (hZ : MeasurableSet Z)
    (h : ∀ P : D.boxes, Witness T.B T.ν V.stableMeasure Z W D P.val C c γ b β r ρ (σ P))

/-- Tests for the initial witness measure.
Keep the order of integration in the witness hypotheses,
including the dependence of the triple on the first future. -/
theorem witness_tests [IsFiniteMeasure (T.ν.withDensity w)]
    {Q : (X × Triple X) × (ℕ → ι) → Prop}
    (hq : ∀ P : D.boxes, ∀ᵐ x ∂T.ν.restrict (Z ∩ P.val.1), ∀ᵐ t ∂σ P x,
      ∀ᵐ y ∂V.E.m.snd.restrict (V.π ⁻¹' P.val.2), Q ((x,t),y)) :
    FullTests (V.witnessMeasure hg hZ h w) Q := by
  let _ := hg.countable.to_subtype
  intro S hs he
  apply Measure.ae_sum_iff.mpr
  intro P
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  let m := V.E.m.snd.restrict (V.π ⁻¹' P.val.2)
  let A := Z ∩ P.val.1
  have ha := hZ.inter (hg.measurable P.val P.property).1
  let κ := (h P).estimates.tripleKernel ha
  have ht : FullTests ((T.ν.withDensity w).restrict A)
      (fun x => ∀ᵐ t ∂κ x, ∀ᵐ y ∂m, Q ((x,t),y)) := by
    intro U _ hu
    refine ((withDensity_absolutelyContinuous T.ν w).restrict A).ae_le ?_
    filter_upwards [hq P,(h P).estimates.tripleKernel_eq ha] with x hx heq
    apply hu
    unfold κ
    rw [heq]
    exact hx
  have hj := ht.compProd (κ := κ) (R := fun z => ∀ᵐ y ∂m, Q (z,y)) (fun _ hx => hx)
  rw [witnessPart,← Measure.compProd_const]
  exact hj.compProd (κ := Kernel.const _ m) (R := Q) (fun _ hx => hx) S hs he

/-- Initial tests on a factor band.
Apply the full set of pasts separately for each prescribed
pair. The second comparison has factor one. -/
theorem initial_reachable [IsFiniteMeasure (T.ν.withDensity w)]
    (hc : 0 ≤ C) (hρ : 0 ≤ ρ) (j : Bool)
    {S : Set ((X × Triple X) × (ℕ → ι))} (hs : MeasurableSet S)
    (hl : ∀ z ∈ S, initialFactor j z ≤ L) :
    FullTests (((V.witnessMeasure hg hZ h w).restrict S).map (initialPair j))
      (V.ReachablePair D C b β r (C*ρ*L) 0) := by
  let Q := fun z => z ∈ S → V.ReachablePair D C b β r (C*ρ*L) 0 (initialPair j z)
  have ht : FullTests (V.witnessMeasure hg hZ h w) Q := by
    apply V.witness_tests hg hZ h
    intro P
    filter_upwards [(h P).follows,(h P).size] with x hf hx
    filter_upwards [hf,hx] with t hf' ht'
    have hs' := ae_of_ae_map V.measurable.aemeasurable
      (show ∀ᵐ y ∂V.E.m.snd.map V.π, y ∈ P.val.2 →
        D.gauge x t.1 y ≤ ENNReal.ofReal (C * ρ * (t.2.2 : ℝ)) ∧
        D.gauge t.1 t.2.1 y ≤ ENNReal.ofReal (C * ρ) from
          (ae_restrict_iff' (hg.measurable P.val P.property).2).mp ht')
    filter_upwards [ae_restrict_of_ae hs',ae_restrict_mem
      ((hg.measurable P.val P.property).2.preimage V.measurable),
      ae_restrict_of_ae (V.pairReady_ae hg hf'.1),
      ae_restrict_of_ae (V.pairReady_ae hg hf'.2)] with y hy hm h₁ h₂
    intro hz
    have hu := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (hl ((x,t),y) hz) (mul_nonneg hc hρ))
    cases j
    · exact reachable_zero (p := ((x,t.1),y)) hf'.1 h₁ ((hy hm).1.trans hu)
    · simp only [initialFactor,ite_true,mul_one] at hu
      exact reachable_zero (p := ((t.1,t.2.1),y)) hf'.2 h₂ ((hy hm).2.trans hu)
  apply FullTests.map (P := fun z => V.ReachablePair D C b β r (C*ρ*L) 0 (initialPair j z))
    _ (measurable_initial j).1 (fun _ hx => hx)
  intro A ha he
  apply (ae_restrict_iff' hs).mpr
  exact ht _ (hs.imp ha) fun x hx hx' => he x (hx hx')

omit [MetricSpace X] in
/-- Endpoint bounds for retained pairs.
Restricting to a band can only decrease each endpoint
measure. The full second endpoint uses threshold one. -/
theorem retained_endpoints {m : Measure (X × (ℕ → ι))}
    {n : Measure ((X × Triple X) × (ℕ → ι))} (j : Bool)
    (h₀ : n.map (pairEndpoint false ∘ initialPair j) ≤ ENNReal.ofReal L • m)
    (h₁ : ∀ t : ℝ, 1 ≤ t → (n.restrict {z | t ≤ initialFactor j z}).map
      (pairEndpoint true ∘ initialPair j) ≤ ENNReal.ofReal (L*t^(-2*γ)) • m)
    (S : Set ((X × Triple X) × (ℕ → ι))) (i : Bool) :
    ((n.restrict S).map (initialPair j)).map (pairEndpoint i) ≤ ENNReal.ofReal L • m := by
  rw [Measure.map_map (measurable_pairEndpoint i) (measurable_initial j).1]
  refine (Measure.map_mono Measure.restrict_le_self
    ((measurable_pairEndpoint i).comp (measurable_initial j).1)).trans ?_
  cases i
  · exact h₀
  have he : {z : (X × Triple X) × (ℕ → ι) | 1 ≤ initialFactor j z} = univ := by
    apply eq_univ_of_forall
    intro z
    cases j
    · exact z.1.2.2.2.property
    · exact le_refl (1:ℝ)
  simpa only [he,Measure.restrict_univ,Real.one_rpow,mul_one] using h₁ 1 le_rfl

end
end Flows.Framework.YoungStructure.Realization
