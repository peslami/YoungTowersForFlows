module

public import Flows.Framework.Cancellation.OriginalTranslation

/-! # Mass of large rectangle displacements in a fixed box -/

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

/-- Projection of a normalized section.
The section mass cancels with the same normalization on the image. -/
theorem past_project {J : Set Y} (hj : MeasurableSet J) :
    (pastMeasure V.E.m.snd (V.π ⁻¹' J)).map V.π = pastMeasure V.stableMeasure J := by
  rw [pastMeasure,pastMeasure,Measure.map_smul _ V.measurable.aemeasurable,
    stableMeasure,Measure.restrict_map V.measurable hj,Measure.map_apply V.measurable hj]

include hg h in
/-- Lower mass at a fixed original future.
The two copies of the normalized section measure recover the
geometric test. The section square contributes one section mass. -/
theorem offset_lower (P : G.boxes) :
    let S := V.π ⁻¹' P.val.2
    ∀ᵐ x ∂T.ν.restrict (Z ∩ P.val.1),
      V.E.m.snd S * ENNReal.ofReal c ≤
        ((σ P x).prod (sectionSquare V.E.m.snd S))
          {q | c * ρ ≤ |V.witnessOffset ((x,q.1),q.2)|} := by
  intro S
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  have hj := (hg.measurable P.val P.property).2
  have hp := (hg.positive P.val P.property).2
  rw [stableMeasure,Measure.map_apply V.measurable hj] at hp
  let _ : IsFiniteMeasure (pastMeasure V.E.m.snd S) :=
    ⟨(past_mass hp).trans_lt ENNReal.one_lt_top⟩
  filter_upwards [(h P).estimates.lower] with x hx
  rw [sectionSquare,Measure.prod_smul_right,smul_apply,smul_eq_mul]
  refine mul_le_mul_right ?_ _
  exact hx.trans_eq (projected_lower_mass T.shift V.measurable (V.past_project hj)
    (σ P x) (c*ρ)).symm

omit [IsFiniteMeasure π₀] in
/-- Integration of a constant section.
The indicator of the displacement test only changes the mass
when the integrand is constant throughout the section. -/
theorem constant_section {E : Type*} [MeasurableSpace E] {m : Measure E}
    [IsFiniteMeasure m] {S : Set E} (hs : MeasurableSet S) (hp : 0 < m S)
    {A : Set (Ω × E × E)}
    (hl : m S * ENNReal.ofReal c ≤ (π₀.prod (sectionSquare m S)) A)
    {F : E → ℝ≥0∞} (hf : ∀ y ∈ S, ∀ y' ∈ S, F y = F y') :
    ENNReal.ofReal c * (∫⁻ y in S, F y ∂m) ≤
      ∫⁻ q in A, F q.2.1 ∂π₀.prod (sectionSquare m S) := by
  obtain ⟨y,hy⟩ := nonempty_of_measure_ne_zero hp.ne'
  have he : (∫⁻ z in S, F z ∂m) = F y * m S := by
    rw [← setLIntegral_const]
    exact lintegral_congr_ae ((ae_restrict_mem hs).mono fun z hz => hf z hz y hy)
  let _ := sectionSquare_finite hp
  have hz : ∀ᵐ z ∂sectionSquare m S, z.1 ∈ S := by
    have hm := sectionSquare_map hp false
    simp only [Bool.false_eq_true,↓reduceIte] at hm
    apply ae_of_ae_map measurable_fst.aemeasurable
    rw [hm]
    exact ae_restrict_mem hs
  have hu : (∫⁻ q in A, F q.2.1 ∂π₀.prod (sectionSquare m S)) =
      F y * (π₀.prod (sectionSquare m S)) A := by
    rw [← setLIntegral_const]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae hz)] with q hq
    exact hf _ hq y hy
  rw [he,hu,mul_comm (ENNReal.ofReal c),mul_assoc]
  exact mul_le_mul_right hl _

/-- Weighted comparison in one box.
At each original future integrate the triple and both pasts.
Keep the original weight on the future. -/
theorem box_lower [IsFiniteMeasure (T.ν.withDensity w)]
    (P : G.boxes) {F : X × (ℕ → ι) → ℝ≥0∞} (hf : Measurable F)
    (he : ∀ x ∈ P.val.1, ∀ y ∈ V.π ⁻¹' P.val.2, ∀ y' ∈ V.π ⁻¹' P.val.2,
      F (x,y) = F (x,y')) :
    let A := Z ∩ P.val.1
    let S := V.π ⁻¹' P.val.2
    let m := (h P).estimates.joint (hZ.inter (hg.measurable P.val P.property).1) w
    ENNReal.ofReal c * (∫⁻ p in A ×ˢ S, F p ∂(T.ν.withDensity w).prod V.E.m.snd) ≤
      ∫⁻ q in V.largeOffsets c ρ, F (q.1.1,q.2.1) ∂m.prod (sectionSquare V.E.m.snd S) := by
  intro A S m
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  have hj := (hg.measurable P.val P.property).2
  have hp := (hg.positive P.val P.property).2
  rw [stableMeasure,Measure.map_apply V.measurable hj] at hp
  let _ := sectionSquare_finite hp
  have ha : MeasurableSet A := hZ.inter (hg.measurable P.val P.property).1
  have hd : MeasurableSet (V.largeOffsets c ρ) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp V.measurable_witnessOffset)
  let H := (V.largeOffsets c ρ).indicator (fun q => F (q.1.1,q.2.1))
  have hm : Measurable H :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd.fst)).indicator hd
  rw [← Measure.prod_restrict,lintegral_prod _ hf.aemeasurable,
    ← lintegral_const_mul _ (hf.lintegral_prod_right'),
    ← lintegral_indicator hd,lintegral_prod _ hm.aemeasurable]
  unfold m joint
  rw [Measure.lintegral_compProd hm.lintegral_prod_right']
  apply lintegral_mono_ae
  apply ((withDensity_absolutelyContinuous T.ν w).restrict A).ae_le
  filter_upwards [ae_restrict_mem ha,V.offset_lower hg h P,
    (h P).estimates.tripleKernel_eq ha] with x hx hl hx'
  rw [hx']
  let p := fun z : Triple X × (ℕ → ι) × (ℕ → ι) => ((x,z.1),z.2)
  have hq : Measurable p := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hu := constant_section (A := p ⁻¹' V.largeOffsets c ρ) (hj.preimage V.measurable) hp hl (he x hx.2)
  rw [← lintegral_indicator (hd.preimage hq),lintegral_prod _] at hu
  · exact hu
  exact (hm.comp hq).aemeasurable

/-- Translation energy on the covered part.
Covariance makes the energy constant along each past section.
Sum the lower bounds with the original future weight. -/
theorem covered_lower [IsFiniteMeasure (T.ν.withDensity w)]
    (hv : EntryEstimates T v γ₁ D r) (n : ℕ) {i : ℕ} (hi : 0 < i) (η : ℝ) (ht : 0 < t) :
    let B := V.symbolicBoxes G
    let W := V.entryDifference B v n i η t
    ENNReal.ofReal c * (∫⁻ p in (Z ×ˢ univ) ∩ B.covered,
      ENNReal.ofReal (shiftEnergy (W p) t) ∂(T.ν.withDensity w).prod V.E.m.snd) ≤
      ∫⁻ q in V.largeOffsets c ρ, ENNReal.ofReal (shiftEnergy (W (q.1.1,q.2.1)) t)
        ∂V.witnessSquare hg hZ h w := by
  intro B W
  let _ := hg.countable.to_subtype
  let A := fun P : G.boxes => (Z ∩ P.val.1) ×ˢ (V.π ⁻¹' P.val.2)
  have he : (Z ×ˢ univ) ∩ B.covered = ⋃ P, A P := by
    unfold B
    rw [V.symbolic_covered]
    ext p
    constructor
    · rintro ⟨hz,hp⟩
      obtain ⟨P,hP,hq⟩ := mem_iUnion₂.mp hp
      exact mem_iUnion.mpr ⟨⟨P,hP⟩,⟨hz.1,hq.1⟩,hq.2⟩
    intro hp
    obtain ⟨P,hq⟩ := mem_iUnion.mp hp
    exact ⟨⟨hq.1.1,trivial⟩,mem_iUnion₂.mpr ⟨P.val,P.property,hq.1.2,hq.2⟩⟩
  have hd : MeasurableSet (V.largeOffsets c ρ) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp V.measurable_witnessOffset)
  rw [he,witnessSquare,Measure.restrict_sum _ hd,lintegral_sum_measure]
  refine (mul_le_mul_right (lintegral_iUnion_le A _) _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro P
  have hB := V.symbolic_geometry hg
  have hm := (V.entryDifference_bounds hB hv n i η ht).1
  refine V.box_lower hg hZ h P
    (measurable_shiftEnergy hm (measurable_const (a := t))).ennreal_ofReal ?_
  intro x hx y hy y' hy'
  have hp : (P.val.1,V.π ⁻¹' P.val.2) ∈ B.boxes := ⟨P.val,P.property,rfl⟩
  exact congrArg ENNReal.ofReal (V.section_shiftEnergy hB hp hx hy hy' v n hi η t t)

end
end Flows.Framework.YoungStructure.Realization
