module

public import Flows.Framework.Cancellation.OffsetMass
public import Flows.Framework.Cancellation.AverageGap

/-! # Weighted comparison on the covered part of the distinguished set -/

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

/-- Upper density comparison.
Use the uniform density bound before restricting to any box. -/
theorem weighted_upper :
    ∃ L : ℝ, 0 < L ∧ ∀ w : X → ℝ≥0∞, Measurable w →
      V.weightedBase w ≤ ENNReal.ofReal L • (T.ν.withDensity w).prod V.E.m.snd := by
  obtain ⟨K,hK,h⟩ := V.E.bounds
  refine ⟨K,hK,fun w hw => ?_⟩
  have hd : Measurable (fun p : X × (ℕ → ι) => w p.1) := hw.comp measurable_fst
  have hh : Measurable (fun p : X × (ℕ → ι) => ENNReal.ofReal (V.E.H p.1 p.2)) := V.E.measurable.ennreal_ofReal
  have he : V.weightedBase w = ((T.ν.prod V.E.m.snd).withDensity
      (fun p => ENNReal.ofReal (V.E.H p.1 p.2))).withDensity (fun p => w p.1) :=
    congrArg (fun m => m.withDensity (fun p => w p.1)) V.E.joint
  rw [V.weighted_product hw,he,← withDensity_mul _ hh hd,← withDensity_smul _ hd]
  exact withDensity_mono (Eventually.of_forall fun p =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (h p.1 p.2).2) (w p.1))

omit [IsFiniteMeasure π₀] in
/-- Comparison of restricted integrals.
Combine the upper density constant with the lower mass
before passing to square roots. -/
theorem mass_comparison {E : Type*} [MeasurableSpace E] {m : Measure E}
    {μ : Measure Ω} {S : Set Ω} {F : Ω → ℝ} {G : E → ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hm : π₀ ≤ ENNReal.ofReal L • μ)
    (hf : Integrable F (π₀.restrict S)) (hg : Integrable G m)
    (hp : ∀ z, 0 ≤ F z) (hq : ∀ z, 0 ≤ G z)
    (hl : ENNReal.ofReal c * (∫⁻ z in S, ENNReal.ofReal (F z) ∂μ) ≤
      ∫⁻ z, ENNReal.ofReal (G z) ∂m) :
    Real.sqrt (∫ z in S, F z ∂π₀) ≤ Real.sqrt (L/c) * Real.sqrt (∫ z, G z ∂m) := by
  have hu := lintegral_mono' (Measure.restrict_mono (s := S) (Subset.refl S) hm)
    (le_refl (fun z => ENNReal.ofReal (F z)))
  rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul] at hu
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ c]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL (integral_nonneg hq))).mp
  rw [ENNReal.ofReal_mul hc.le,ENNReal.ofReal_mul hL,
    ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hp),
    ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hq)]
  refine (mul_le_mul_right hu _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right hl _

omit [IsFiniteMeasure π₀] in
/-- Splitting a restricted energy.
Separate the covered and uncovered contributions before
applying the bounds on the two sets. -/
theorem split_energy {F : Ω → ℝ} (hi : Integrable F π₀)
    (hp : ∀ z, 0 ≤ F z) (S : Set Ω) {A : Set Ω} (ha : MeasurableSet A) :
    Real.sqrt (∫ z in S, F z ∂π₀) ≤
      Real.sqrt (∫ z in S ∩ A, F z ∂π₀) + Real.sqrt (∫ z in S \ A, F z ∂π₀) := by
  have he := integral_add_compl ha (hi.restrict (s := S))
  rw [Measure.restrict_restrict ha,Measure.restrict_restrict ha.compl,
    inter_comm A S,inter_comm Aᶜ S,← sdiff_eq] at he
  rw [← he,Real.sqrt_le_iff,add_sq,Real.sq_sqrt (integral_nonneg hp),
    Real.sq_sqrt (integral_nonneg hp)]
  exact ⟨by positivity,add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl⟩

/-- Weighted energy on the covered part.
Convert the lower mass comparison into a bound for the
restricted norm using the upper density constant. -/
theorem covered_energy [IsFiniteMeasure (T.ν.withDensity w)]
    [IsFiniteMeasure (V.weightedBase w)]
    (hv : EntryEstimates T v γ₁ D r) (n : ℕ) {i : ℕ} (hi : 0 < i) (η : ℝ) (ht : 0 < t)
    (hc : 0 < c) (hL : 0 ≤ L)
    (hm : V.weightedBase w ≤ ENNReal.ofReal L • (T.ν.withDensity w).prod V.E.m.snd) :
    let B := V.symbolicBoxes G
    let W := V.entryDifference B v n i η t
    let m := (V.witnessSquare hg hZ h w).restrict (V.largeOffsets c ρ)
    Integrable (fun q => shiftEnergy (W (q.1.1,q.2.1)) t) m →
      Real.sqrt (∫ p in (Z ×ˢ univ) ∩ B.covered, shiftEnergy (W p) t ∂V.weightedBase w) ≤
        Real.sqrt (L/c) * Real.sqrt (∫ q, shiftEnergy (W (q.1.1,q.2.1)) t ∂m) := by
  intro B W m hj
  obtain ⟨hf,hb⟩ := V.entryDifference_bounds (V.symbolic_geometry hg) hv n i η ht
  exact mass_comparison hc hL hm (shiftEnergy_product hf hb t).1 hj
    (fun _ => shiftEnergy_nonneg _ _) (fun _ => shiftEnergy_nonneg _ _)
    (V.covered_lower hg hZ h hv n hi η ht)

end
end Flows.Framework.YoungStructure.Realization
