module

public import Flows.Framework.Cancellation.VisitBase

/-! # Replacing the past inside a box -/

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

variable {S : Set (X × (ℕ → ι))}

/-- Replacement measure.
Keep the future fixed and integrate the new past against
the normalized restriction on the unique active section.
Outside the boxes keep the original point. -/
def replacePast (B : Boxes.Data X (ℕ → ι)) (p : X × (ℕ → ι)) :
    Measure (X × (ℕ → ι)) := by
  classical
  exact if h : ∃ i, p.2 ∈ B.slice p.1 i then
    (Boxes.pastMeasure (V.E.K p.1) (B.slice p.1 h.choose)).map (Prod.mk p.1)
    else Measure.dirac p

/-- Averaged indicator.
Use the real section mean to evaluate the replacement measure
on a measurable set. -/
def boxIndicator (B : Boxes.Data X (ℕ → ι)) (S : Set (X × (ℕ → ι))) (p : X × (ℕ → ι)) :=
  B.plaqueMean (V.E.K p.1) p.1 (fun y => S.indicator (1 : X × (ℕ → ι) → ℝ) (p.1,y)) p.2

/-- Measurability of the averaged indicator.
The profile is constant in height, so evaluate at height zero. -/
theorem measurable_boxIndicator (h : Boxes.Geometry ν μ Z weights C α r B)
    (hs : MeasurableSet S) : Measurable (V.boxIndicator B S) := by
  let U := fun (p : X × (ℕ → ι)) (_ : ℝ) => S.indicator (1 : X × (ℕ → ι) → ℝ) p
  have hm : Measurable (uncurry U) := (measurable_one.indicator hs).comp measurable_fst
  exact (V.measurable_stableBox h hm).comp (measurable_id.prodMk (measurable_const (a := (0:ℝ))))

/-- Evaluation on sets.
On a null section the normalized restriction is zero. This
convention agrees with the defining integral of the average. -/
theorem replacePast_apply (h : Boxes.Geometry ν μ Z weights C α r B)
    (hs : MeasurableSet S) (p : X × (ℕ → ι)) :
    V.replacePast B p S = ENNReal.ofReal (V.boxIndicator B S p) ∧
    0 ≤ V.boxIndicator B S p := by
  classical
  let _ : IsFiniteMeasure (V.E.K p.1) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
  have hw := h.sectionMean (V.E.K p.1) p.1
    (fun y => S.indicator (1 : X × (ℕ → ι) → ℝ) (p.1,y))
  unfold replacePast boxIndicator
  split
  next hi =>
    let A := B.slice p.1 hi.choose
    let m := Boxes.pastMeasure (V.E.K p.1) A
    have hm : m univ ≤ 1 := by
      by_cases hz : V.E.K p.1 A = 0
      · simp [m,Boxes.pastMeasure,Measure.restrict_eq_zero.mpr hz]
      exact (Boxes.past_mass (pos_of_ne_zero hz)).le
    have hf : Measurable (Prod.mk p.1 : (ℕ → ι) → X × (ℕ → ι)) :=
      measurable_const.prodMk measurable_id
    have he : (fun y => S.indicator (1 : X × (ℕ → ι) → ℝ) (p.1,y)) =
        (Prod.mk p.1 ⁻¹' S).indicator 1 := by
      funext y
      simp [indicator,mem_preimage]
    rw [hw.inside hi.choose hi.choose_spec,Measure.map_apply hf hs,he,
      integral_indicator_one (hs.preimage hf),Measure.real,
      ENNReal.ofReal_toReal ((measure_mono (subset_univ _) : m _ ≤ m univ).trans_lt
        (hm.trans_lt ENNReal.one_lt_top)).ne]
    exact ⟨rfl,ENNReal.toReal_nonneg⟩
  next hi =>
    have hc : p.2 ∈ (⋃ i, B.slice p.1 i)ᶜ := fun he => hi (mem_iUnion.mp he)
    rw [hw.outside hc,Measure.dirac_apply' _ hs]
    by_cases hp : p ∈ S <;> simp [hp]

/-- Measurable replacement.
The averaged indicators determine measurability of the measure. -/
theorem measurable_replacePast (h : Boxes.Geometry ν μ Z weights C α r B) :
    Measurable (V.replacePast B) := by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  simp_rw [(V.replacePast_apply h hs _).1]
  exact (V.measurable_boxIndicator h hs).ennreal_ofReal

/-- Invariance on a single plaque.
Integrate the averaged indicator against the original conditional
measure. The section means preserve its integral. -/
theorem replacePast_plaque (h : Boxes.Geometry ν μ Z weights C α r B)
    (hs : MeasurableSet S) (x : X) :
    (∫⁻ y, V.replacePast B (x,y) S ∂V.E.K x) =
      ∫⁻ y, S.indicator (1 : X × (ℕ → ι) → ℝ≥0∞) (x,y) ∂V.E.K x := by
  let _ := h.countable.to_subtype
  let _ : IsFiniteMeasure (V.E.K x) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
  let f := fun y => S.indicator (1 : X × (ℕ → ι) → ℝ) (x,y)
  let g := fun y => V.boxIndicator B S (x,y)
  have hf : Measurable f :=
    (measurable_one.indicator hs).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable g :=
    (V.measurable_boxIndicator h hs).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun y => f y ^ 2) (V.E.K x) := by
    apply (integrable_const (1 : ℝ)).mono' (hf.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun y => by by_cases hy : (x,y) ∈ S <;> simp [f,hy]
  have hw : Boxes.SectionMean (V.E.K x) (B.slice x) f g := h.sectionMean (V.E.K x) x f
  have hj : Integrable (fun y => g y ^ 2) (V.E.K x) := (hw.square hi).1
  have hfi := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi).integrable
    (by norm_num)
  have hgi := ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hj).integrable
    (by norm_num)
  have hp : 0 ≤ᵐ[V.E.K x] g := Eventually.of_forall fun y => (V.replacePast_apply h hs (x,y)).2
  have hq : 0 ≤ᵐ[V.E.K x] f :=
    Eventually.of_forall fun y => by by_cases hy : (x,y) ∈ S <;> simp [f,hy]
  simp_rw [(V.replacePast_apply h hs _).1]
  change (∫⁻ y, ENNReal.ofReal (g y) ∂V.E.K x) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hgi hp,hw.integral_eq hfi hgi,
    ofReal_integral_eq_lintegral_ofReal hfi hq]
  exact lintegral_congr fun y => by by_cases hy : (x,y) ∈ S <;> simp [f,hy]

/-- Replacement inside a box.
The active section agrees with the entire past factor of
the box containing the point. -/
theorem replacePast_inside (h : Boxes.Geometry ν μ Z weights C α r B)
    {P : Set X × Set (ℕ → ι)} (hp : P ∈ B.boxes)
    {p : X × (ℕ → ι)} (hx : p ∈ P.1 ×ˢ P.2) :
    V.replacePast B p = (Boxes.pastMeasure (V.E.K p.1) P.2).map (Prod.mk p.1) := by
  classical
  have hi : ∃ i, p.2 ∈ B.slice p.1 i := ⟨⟨P,hp⟩,hx⟩
  have he : hi.choose.val = P := by
    by_contra hn
    exact Set.disjoint_left.mp (h.disjoint hi.choose.property hp hn) hi.choose_spec hx
  have hs : B.slice p.1 hi.choose = P.2 := by
    rw [show hi.choose = (⟨P,hp⟩ : B.boxes) from Subtype.ext he]
    exact Set.ext fun _ => ⟨fun hv => hv.2,fun hv => ⟨hx.1,hv⟩⟩
  rw [replacePast,dite_eq_left hi,hs]

/-- Replacement off the boxes.
Uncovered points are unchanged. -/
theorem replacePast_outside {p : X × (ℕ → ι)} (hp : p ∉ B.covered) :
    V.replacePast B p = Measure.dirac p := by
  classical
  have he : ¬ ∃ i, p.2 ∈ B.slice p.1 i := by
    rintro ⟨i,hi⟩
    exact hp (mem_iUnion₂.mpr ⟨i.val,i.property,hi⟩)
  rw [replacePast,dite_eq_right he]

end
end Flows.Framework.YoungStructure.Realization
