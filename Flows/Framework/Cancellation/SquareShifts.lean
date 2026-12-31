module

public import Flows.Framework.Cancellation.RectangleCost

/-! # Transport of height increments to the witness square -/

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
open EndpointBounds
variable {G : Boxes.Data X Y} {b ρ : ℝ} {w : X → ℝ≥0∞}
    {σ : G.boxes → TripleMeasures X}
    (hg : Geometry T.ν V.stableMeasure Z weights C α r G) (hZ : MeasurableSet Z)
    (h : ∀ P : G.boxes, Witness T.B T.ν V.stableMeasure Z weights G P.val C c γ b β r ρ (σ P))

/-- Future projections.
The first past and either the original future or the first
future of the triple obey the initial endpoint bounds. -/
theorem square_endpoints :
    ∃ K : ℝ, 0 < K ∧ ∀ {G : Boxes.Data X Y} {Z : Set X} {W : Set (X → ℝ≥0∞)}
      {C α β b r c γ ρ : ℝ} {σ : G.boxes → TripleMeasures X}
      (hg : Geometry T.ν V.stableMeasure Z W C α r G) (hZ : MeasurableSet Z)
      (h : ∀ P : G.boxes, Witness T.B T.ν V.stableMeasure Z W G P.val C c γ b β r ρ (σ P))
      {w : X → ℝ≥0∞} [IsFiniteMeasure (T.ν.withDensity w)], Measurable w → w ∈ W →
      ∀ j : Bool, (V.witnessSquare hg hZ h w).map
        (pairEndpoint false ∘ initialPair j ∘ witnessSide false) ≤
          ENNReal.ofReal (max 1 C * K) • V.weightedBase w := by
  obtain ⟨K,hK,hm⟩ := V.initial_endpoints
  refine ⟨K,hK,?_⟩
  intro G Z W C α β b r c γ ρ σ hg hZ h w _ hw hw' j
  have H := (hm hg hZ h hw hw' j).1
  rw [← V.witnessSquare_map hg hZ h w false,
    Measure.map_map ((measurable_pairEndpoint false).comp (measurable_initial j).1)
      (measurable_witnessSide false)] at H
  exact H

/-- Translation with an almost-everywhere bound.
Replace the shift by zero on the exceptional set before
applying the uniform variable shift estimate. -/
theorem ae_entry_shift {m : Measure (X × (ℕ → ι))} [IsFiniteMeasure m]
    {p : Ω → X × (ℕ → ι)} {d : ℝ}
    (h : Boxes.Geometry ν μ Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (he : 0 < η) (he' : η ≤ 1) (n i : ℕ) (ht : 0 < t) (ht' : t ≤ 1)
    (hp : Measurable p) (hL : 0 ≤ L) (hn : π₀.map p ≤ ENNReal.ofReal L • m)
    (hb : Measurable Λ) (hd : 0 ≤ d) (hs : ∀ᵐ z ∂π₀, |Λ z| ≤ d) :
    let W := V.entryDifference B v n i η t
    Integrable (fun z => shiftEnergy (W (p z)) (Λ z)) π₀ ∧
    Real.sqrt (∫ z, shiftEnergy (W (p z)) (Λ z) ∂π₀) ≤
      5 * Real.sqrt L * min 1 ((d/t)^η) * V.entryWidth m B v n i η := by
  intro W
  let S := {z | |Λ z| ≤ d}
  have hS : MeasurableSet S := measurableSet_le (continuous_abs.measurable.comp hb) measurable_const
  have hj (z) : |S.indicator Λ z| ≤ d := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact hz
    rw [indicator_of_notMem hz,abs_zero]
    exact hd
  obtain ⟨hi,hu⟩ := V.entry_variable_shift h hv hc ha he he' n i ht ht'
    hp hL hn (hb.indicator hS) hd hj
  have heq : (fun z => shiftEnergy (W (p z)) (S.indicator Λ z)) =ᵐ[π₀]
      fun z => shiftEnergy (W (p z)) (Λ z) := by
    filter_upwards [hs] with z hz
    rw [indicator_of_mem (show z ∈ S from hz)]
  exact ⟨hi.congr heq,(integral_congr_ae heq).symm ▸ hu⟩

omit [IsFiniteMeasure π₀] in
/-- Measurable residual shift.
The number of full steps is the integer part of the ratio. -/
theorem measurable_residual (hΛ : Measurable Λ) (t : ℝ) :
    Measurable (fun z => t - (⌊t / |Λ z|⌋₊ : ℝ) * |Λ z|) := by
  have hd : Measurable (fun z => |Λ z|) := continuous_abs.measurable.comp hΛ
  have hm : Measurable (fun x : ℝ => (⌊x⌋₊ : ℝ)) :=
    Monotone.measurable (fun _ _ h => Nat.cast_le.mpr (Nat.floor_mono h))
  exact measurable_const.sub ((hm.comp (measurable_const.div hd)).mul hd)

omit [IsFiniteMeasure π₀] in
/-- Integrated two-term estimate.
Control the first cost on the whole space and the second
on the specified set without normalizing its measure. -/
theorem restricted_cost {A B D : Ω → ℝ} {S : Set Ω}
    (ha : Measurable A) (ha' : ∀ z, 0 ≤ A z) (hb : Integrable B π₀)
    (hb' : ∀ z, 0 ≤ B z) (hd : Integrable D (π₀.restrict S)) (hd' : ∀ z, 0 ≤ D z)
    (hK : 0 ≤ K) (h : ∀ᵐ z ∂π₀.restrict S, A z ≤ 2*K^2*B z + 2*D z) :
    Integrable A (π₀.restrict S) ∧
      Real.sqrt (∫ z in S, A z ∂π₀) ≤
        2*(K*Real.sqrt (∫ z, B z ∂π₀) + Real.sqrt (∫ z in S, D z ∂π₀)) := by
  have hi := (hb.restrict (s := S)).const_mul (2*K^2)
  have hj := hd.const_mul 2
  have hf := (hi.add hj).mono_nonneg ha.aestronglyMeasurable (Eventually.of_forall ha') h
  have hu := integral_mono_ae hf (hi.add hj) h
  simp only [Pi.add_apply] at hu
  rw [integral_add hi hj,integral_const_mul,integral_const_mul] at hu
  have hp := setIntegral_le_integral (s := S) hb (Eventually.of_forall hb')
  have hx : 0 ≤ ∫ z, B z ∂π₀ := integral_nonneg hb'
  have hy : 0 ≤ ∫ z in S, D z ∂π₀ := integral_nonneg hd'
  refine ⟨hf,Real.sqrt_le_iff.mpr ⟨by positivity,hu.trans ?_⟩⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*K^2 by positivity)) le_rfl).trans ?_
  rw [mul_pow,add_sq,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy]
  nlinarith [show 0 ≤ K^2 * (∫ z, B z ∂π₀) by positivity,
    show 0 ≤ K * Real.sqrt (∫ z, B z ∂π₀) * Real.sqrt (∫ z in S, D z ∂π₀) by positivity]

end
end Flows.Framework.YoungStructure.Realization
