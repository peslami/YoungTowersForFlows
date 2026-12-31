module

public import Flows.Framework.Cancellation.BoxSectionMean
public import Flows.Framework.Cancellation.ReturnIteration

/-! # Measurability of the partial average in stable coordinates -/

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

/-- Partial average over the past.
Use the conditional measure at the given future and hold
the height over the stable origin fixed throughout. -/
def stableBox (B : Boxes.Data X (ℕ → ι)) (U : X × (ℕ → ι) → ℝ → ℝ)
    (p : X × (ℕ → ι)) (s : ℝ) :=
  B.plaqueMean (V.E.K p.1) p.1 (fun y => U (p.1,y) s) p.2

private theorem indicator_param {D E : Type*} [MeasurableSpace D] [MeasurableSpace E]
    {a : D → E} {w : D → E → ℝ} {S : Set E} (ha : Measurable a)
    (hs : MeasurableSet S) (hw : Measurable (fun z => w z (a z))) :
    Measurable (fun z => S.indicator (w z) (a z)) := by
  convert hw.indicator (hs.preimage ha) using 1
  funext z
  by_cases hz : a z ∈ S
  · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ a ⁻¹' S from hz)]
  · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ a ⁻¹' S from hz)]

/-- Measurable normalized integral.
Integrate the restricted profile before dividing by the mass.
The formula also holds for a section of mass zero. -/
theorem measurable_boxIntegral (hm : Measurable (uncurry U))
    {A : Set (ℕ → ι)} (ha : MeasurableSet A) :
    Measurable (fun p : X × ℝ => ∫ y, U (p.1,y) p.2 ∂Boxes.pastMeasure (V.E.K p.1) A) := by
  have hi : Measurable (uncurry (fun (p : X × (ℕ → ι)) s => A.indicator (fun y => U (p.1,y) s) p.2)) := by
    exact indicator_param (w := fun (z : (X × (ℕ → ι)) × ℝ) y => U (z.1.1,y) z.2)
      (measurable_snd.comp measurable_fst) ha hm
  have he := V.measurable_stableMean hi
  unfold uncurry stableMean at he
  simp only [integral_indicator ha] at he
  have eq : (fun p : X × ℝ => ∫ y, U (p.1,y) p.2 ∂Boxes.pastMeasure (V.E.K p.1) A) =
      fun p => ((V.E.K p.1 A)⁻¹).toReal * ∫ y in A, U (p.1,y) p.2 ∂V.E.K p.1 := by
    funext p
    rw [Boxes.pastMeasure,integral_smul_measure,smul_eq_mul]
  rw [eq]
  exact (((V.E.K.measurable_coe ha).comp measurable_fst).inv.ennreal_toReal).mul he

/-- Joint measurability of the partial average.
The disjoint box sum and the term on the uncovered set
are measurable in both coordinates and the height. -/
theorem measurable_stableBox (h : Boxes.Geometry ν μ Z weights C α r B)
    (hm : Measurable (uncurry U)) : Measurable (uncurry (V.stableBox B U)) := by
  let _ := h.countable.to_subtype
  have hc : MeasurableSet B.covered :=
    MeasurableSet.biUnion h.countable fun P hp =>
      (h.measurable P hp).1.prod (h.measurable P hp).2
  let t := fun (P : B.boxes) (z : (X × (ℕ → ι)) × ℝ) =>
    (P.val.1 ×ˢ P.val.2).indicator
      (fun _ => ∫ v, U (z.1.1,v) z.2 ∂Boxes.pastMeasure (V.E.K z.1.1) P.val.2) z.1
  have ht : ∀ P, Measurable (t P) := by
    intro P
    obtain ⟨hx,hy⟩ := h.measurable P.val P.property
    have hz : Measurable (fun z : (X × (ℕ → ι)) × ℝ => (z.1.1,z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hi := (V.measurable_boxIntegral hm hy).comp hz
    exact indicator_param (w := fun (z : (X × (ℕ → ι)) × ℝ) (_ : X × (ℕ → ι)) =>
      ∫ v, U (z.1.1,v) z.2 ∂Boxes.pastMeasure (V.E.K z.1.1) P.val.2)
      measurable_fst (hx.prod hy) hi
  have ho := indicator_param (w := fun (z : (X × (ℕ → ι)) × ℝ) (p : X × (ℕ → ι)) =>
    U (z.1.1,p.2) z.2) measurable_fst hc.compl hm
  exact ho.add (Measurable.tsum (f := t) ht)

/-- Reassembly of integrable sections.
The integral of the absolute value over the past controls
integrability on the full product. -/
theorem integrable_of_stableMean (hm : Measurable (uncurry U))
    (hs : ∀ᵐ p ∂T.ν.prod (volume : Measure ℝ), Integrable (fun y => U (p.1,y) p.2) (V.E.K p.1))
    (ht : Integrable (uncurry (V.stableMean (fun p s => |U p s|))) (T.ν.prod volume)) :
    Integrable (uncurry U) (V.E.m.prod volume) := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  apply (V.past_first_preserves.integrable_comp hm.aestronglyMeasurable).mp
  apply (Measure.integrable_compProd_iff
    (hm.comp V.past_first_preserves.measurable).aestronglyMeasurable).mpr
  simp only [heightKernel,ProbabilityTheory.Kernel.comap_apply,Real.norm_eq_abs]
  exact ⟨hs,ht⟩

/-- Contraction in stable coordinates.
Integrate the square bound on each plaque over the future
marginal and Lebesgue measure in height. -/
theorem stableBox_square (h : Boxes.Geometry ν μ Z weights C α r B)
    (hu : V.SquareProfile U) :
    V.SquareProfile (V.stableBox B U) ∧
    (∫ z, uncurry (V.stableBox B U) z ^ 2 ∂V.E.m.prod volume) ≤
      ∫ z, uncurry U z ^ 2 ∂V.E.m.prod volume := by
  let _ := h.countable.to_subtype
  let G := V.stableBox B U
  have hm := V.measurable_stableBox h hu.1
  have hm2 : Measurable (uncurry (fun p s => G p s ^ 2)) := hm.pow_const 2
  obtain ⟨hs,hj,he⟩ := V.integral_stableMean (U := fun p s => U p s ^ 2) hu.2
  simp only [abs_of_nonneg (sq_nonneg (_ : ℝ))] at hj
  have hb : ∀ᵐ p ∂T.ν.prod (volume : Measure ℝ),
      Integrable (fun y => G (p.1,y) p.2 ^ 2) (V.E.K p.1) ∧
      uncurry (V.stableMean (fun z s => G z s ^ 2)) p ≤
      uncurry (V.stableMean (fun z s => U z s ^ 2)) p := by
    filter_upwards [hs] with p hp
    let _ : IsFiniteMeasure (V.E.K p.1) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
    exact (h.sectionMean (V.E.K p.1) p.1 (fun y => U (p.1,y) p.2)).square hp
  have ht := hj.mono' (V.measurable_stableMean hm2).aestronglyMeasurable
    (hb.mono fun p hp => by
      rw [Real.norm_of_nonneg (show 0 ≤ uncurry (V.stableMean (fun z s => G z s ^ 2)) p
        from integral_nonneg fun _ => sq_nonneg _)]
      exact hp.2)
  have hi := V.integrable_of_stableMean hm2 (hb.mono fun _ hp => hp.1)
    (by simpa only [abs_of_nonneg (sq_nonneg (_ : ℝ))] using ht)
  refine ⟨⟨hm,hi⟩,?_⟩
  exact (V.integral_stableMean hi).2.2.symm.trans_le
    ((integral_mono_ae ht hj (hb.mono fun _ hp => hp.2)).trans_eq he)

end
end Flows.Framework.YoungStructure.Realization
