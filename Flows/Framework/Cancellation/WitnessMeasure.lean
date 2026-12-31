module

public import Flows.Framework.Cancellation.EndpointProduct

/-! # The initial measure for both ordered pairs -/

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
open Boxes
variable {D : Boxes.Data X Y} {Z : Set X} {W : Set (X → ℝ≥0∞)}
    {C α β b r : ℝ} {x z : X} {y v : ℕ → ι}
open EndpointBounds
variable {c γ ρ : ℝ} {w : X → ℝ≥0∞}
    {σ : D.boxes → TripleMeasures X}
    (hg : Geometry T.ν V.stableMeasure Z W C α r D) (hZ : MeasurableSet Z)
    (h : ∀ P : D.boxes, Witness T.B T.ν V.stableMeasure Z W D P.val C c γ b β r ρ (σ P))

/-- Contribution from one box.
Use the restricted past marginal directly. Its mass supplies
the box factor multiplying the normalized restriction. -/
def witnessPart (w : X → ℝ≥0∞) (P : D.boxes) :=
  ((h P).estimates.joint (hZ.inter (hg.measurable P.val P.property).1) w).prod
    (V.E.m.snd.restrict (V.π ⁻¹' P.val.2))

/-- Initial witness measure.
Retain the original future, both futures of the triple, its
factor and the common past until the endpoint is selected. -/
def witnessMeasure (w : X → ℝ≥0∞) := Measure.sum (V.witnessPart hg hZ h w)

include hg in
/-- Summation on the symbolic extension.
Index the inverse images of the boxes by the original family.
Disjointness follows before projecting the witness variables. -/
theorem witness_sum {A : Type*} [MeasurableSpace A] {q : D.boxes → Measure A}
    {f : A → X × (ℕ → ι)} (hf : Measurable f) {L : ℝ≥0∞}
    (hq : ∀ P, (q P).map f ≤ L • ((T.ν.withDensity w).prod V.E.m.snd).restrict
      (P.val.1 ×ˢ (V.π ⁻¹' P.val.2))) :
    (Measure.sum q).map f ≤ L • (T.ν.withDensity w).prod V.E.m.snd := by
  let _ := hg.countable.to_subtype
  apply endpoint_sum hf _ _ hq
  · intro P
    obtain ⟨ha,hb⟩ := hg.measurable P.val P.property
    exact ha.prod (hb.preimage V.measurable)
  intro P Q hn
  have he := hg.disjoint P.property Q.property (fun h' => hn (Subtype.ext h'))
  exact Set.disjoint_left.mpr fun a ha hb => Set.disjoint_left.mp he
    (show (a.1,V.π a.2) ∈ P.val.1 ×ˢ P.val.2 from ha) hb

/-- Original endpoint.
The first pair starts at the original future. Its endpoint
measure is bounded by the weighted product with coefficient one. -/
theorem witness_original (hw : Measurable w) [IsFiniteMeasure (T.ν.withDensity w)] :
    (V.witnessMeasure hg hZ h w).map (Prod.map Prod.fst id) ≤
      (T.ν.withDensity w).prod V.E.m.snd := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  rw [← one_smul ℝ≥0∞ ((T.ν.withDensity w).prod V.E.m.snd)]
  apply V.witness_sum hg (measurable_fst.prodMap measurable_id)
  intro P
  apply endpoint_prod measurable_fst
  rw [(h P).estimates.joint_original _ hw,one_smul]
  exact Measure.restrict_mono_set _ inter_subset_right

/-- Endpoint carrying the factor.
The restriction precedes the projection. No bound on the
number of boxes is required. -/
theorem witness_first (hw : Measurable w) (hw' : w ∈ W)
    [IsFiniteMeasure (T.ν.withDensity w)] {t : ℝ} (ht : 1 ≤ t) :
    ((V.witnessMeasure hg hZ h w).restrict (Prod.fst ⁻¹' factorTail X t)).map
      (Prod.map (fun p => p.2.1) id) ≤
      ENNReal.ofReal (C * t^(-2*γ)) • (T.ν.withDensity w).prod V.E.m.snd := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  rw [witnessMeasure,Measure.restrict_sum _ ((measurable_factorTail t).preimage measurable_fst)]
  apply V.witness_sum hg ((measurable_fst.comp measurable_snd).prodMap measurable_id)
  intro P
  rw [witnessPart,tail_prod]
  exact endpoint_prod (measurable_fst.comp measurable_snd)
    ((h P).estimates.joint_first _ hw hw' (hg.measurable P.val P.property).1
      ((h P).support.mono fun _ hz => hz.mono fun _ hu => hu.1) ht) _

/-- Final endpoint.
The second future of the triple has the uniform bound with
no factor restriction. -/
theorem witness_second (hw : Measurable w) (hw' : w ∈ W)
    [IsFiniteMeasure (T.ν.withDensity w)] :
    (V.witnessMeasure hg hZ h w).map (Prod.map (fun p => p.2.2.1) id) ≤
      ENNReal.ofReal C • (T.ν.withDensity w).prod V.E.m.snd := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  apply V.witness_sum hg ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMap
    measurable_id)
  intro P
  exact endpoint_prod (measurable_fst.comp (measurable_snd.comp measurable_snd))
    ((h P).estimates.joint_second _ hw hw' (hg.measurable P.val P.property).1
      ((h P).support.mono fun _ hz => hz.mono fun _ hu => hu.2)) _

/-- Finite initial mass.
The original endpoint already controls the full mass. -/
theorem witness_finite (hw : Measurable w) [IsFiniteMeasure (T.ν.withDensity w)] :
    IsFiniteMeasure (V.witnessMeasure hg hZ h w) := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  have he := V.witness_original hg hZ h hw univ
  rw [Measure.map_apply (measurable_fst.prodMap measurable_id) MeasurableSet.univ,
    preimage_univ] at he
  exact ⟨he.trans_lt (measure_lt_top _ _)⟩

/-- Future density on a product.
The weighted product is obtained by taking the density of
the future coordinate with respect to the original product. -/
theorem weighted_product (hw : Measurable w) :
    (T.ν.withDensity w).prod V.E.m.snd =
      (T.ν.prod V.E.m.snd).withDensity (fun p => w p.1) := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  have hd : Measurable (fun p : X × (ℕ → ι) => w p.1) := hw.comp measurable_fst
  ext S hs
  have hi : Measurable (S.indicator (1 : X × (ℕ → ι) → ℝ≥0∞)) := measurable_one.indicator hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one (μ :=
    (T.ν.prod V.E.m.snd).withDensity (fun p => w p.1)) hs,
    lintegral_withDensity_eq_lintegral_mul _ hd hi,
    lintegral_prod _ hi.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hw hi.lintegral_prod_right',
    lintegral_prod _ (hd.mul hi).aemeasurable]
  apply lintegral_congr
  intro x
  exact (lintegral_const_mul (w x) (hi.comp (measurable_const.prodMk measurable_id))).symm

/-- Comparison to the weighted joint measure.
A single lower density bound suffices for every weight. -/
theorem product_le_weightedBase :
    ∃ K : ℝ, 0 < K ∧ ∀ w : X → ℝ≥0∞, Measurable w →
      (T.ν.withDensity w).prod V.E.m.snd ≤ ENNReal.ofReal K • V.weightedBase w := by
  obtain ⟨K,hK,hb⟩ := V.E.bounds
  refine ⟨K,hK,fun w hw => ?_⟩
  have hd : Measurable (fun p : X × (ℕ → ι) => w p.1) := hw.comp measurable_fst
  have hh : Measurable (fun p : X × (ℕ → ι) => ENNReal.ofReal (V.E.H p.1 p.2)) :=
    V.E.measurable.ennreal_ofReal
  have he : V.weightedBase w = ((T.ν.prod V.E.m.snd).withDensity
      (fun p => ENNReal.ofReal (V.E.H p.1 p.2))).withDensity (fun p => w p.1) :=
    congrArg (fun m => m.withDensity (fun p => w p.1)) V.E.joint
  rw [V.weighted_product hw,he,← withDensity_mul _ hh hd,
    ← withDensity_smul _ (hh.mul hd)]
  apply withDensity_mono
  refine Eventually.of_forall fun p => ?_
  simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul,← mul_assoc,← ENNReal.ofReal_mul hK.le]
  exact le_mul_of_one_le_left (by positivity)
    (ENNReal.one_le_ofReal.mpr (by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hK).mp (hb _ _).1))

end
end Flows.Framework.YoungStructure.Realization
