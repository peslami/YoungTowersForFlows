module

public import Flows.Framework.ReturnMaps.InfiniteFutures
public import Flows.Framework.ReturnMaps.PlaqueJacobian

/-! # Removing ambiguous departures simultaneously on all branches -/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι : Type*} [MeasurableSpace X] {B : BranchData X Y ι}
    {F : X → X} {A : ι → Set X} {μ : Measure X} {q : ι → X → ℝ}

/-- Inverse branch null sets. Positivity of the
weight suffices before the reference law is made invariant. -/
theorem ReferenceLaw.inverse_null (g : ReferenceLaw B q F A μ)
    (hq : ∀ i x, 0 < q i x) (i : ι) {s : Set X} (hs : MeasurableSet s) (hn : μ s = 0) :
    μ (B.inverse i ⁻¹' s) = 0 := by
  let f := s.indicator fun _ => (1 : ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hs
  have he := (g.change i f hf).symm
  have hz : (μ.restrict (A i)) s = 0 :=
    le_antisymm ((Measure.restrict_le_self (μ := μ) s).trans hn.le) bot_le
  rw [show (∫⁻ x in A i, f x ∂μ) = 0 by
    simp [f,lintegral_indicator hs,hz]] at he
  have hm : Measurable (fun x => ENNReal.ofReal (q i x) * f (B.inverse i x)) :=
    (g.measurable i).ennreal_ofReal.mul (hf.comp (g.inverse i))
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [(lintegral_eq_zero_iff hm).mp he] with x hx
  intro h
  have h1 : f (B.inverse i x) = 1 := indicator_of_mem (show B.inverse i x ∈ s from h) _
  exact (ENNReal.ofReal_pos.mpr (hq i x)).ne' (by simpa [h1] using hx)

/-- Simultaneous restriction. Intersect the
preimages of a full set by all finite compositions. -/
theorem invariant_subset [Countable ι] (f : ι → X → X) (hf : ∀ i, Measurable (f i))
    (hn : ∀ i s, MeasurableSet s → μ s = 0 → μ (f i ⁻¹' s) = 0)
    (s : Set X) (hs : MeasurableSet s) (ha : ∀ᵐ x ∂μ, x ∈ s) :
    ∃ D : Set X, MeasurableSet D ∧ (∀ᵐ x ∂μ, x ∈ D) ∧ D ⊆ s ∧ ∀ i, MapsTo (f i) D D := by
  let E (w : List ι) := w.foldr (fun i t => f i ⁻¹' t) s
  have h (w : List ι) : MeasurableSet (E w) ∧ ∀ᵐ x ∂μ, x ∈ E w := by
    induction w with
    | nil => exact ⟨hs,ha⟩
    | cons i w ih =>
      exact ⟨hf i ih.1,ae_iff.mpr (hn i (E w)ᶜ ih.1.compl (ae_iff.mp ih.2))⟩
  refine ⟨⋂ w, E w,MeasurableSet.iInter fun w => (h w).1,?_,
    fun x hx => mem_iInter.mp hx [],?_⟩
  · simp only [mem_iInter,ae_all_iff]
    exact fun w => (h w).2
  intro i x hx
  exact mem_iInter.mpr fun w => mem_iInter.mp hx (i :: w)

/-- Unambiguous futures. Discard a single null set
for the forward map and every inverse branch. Each restricted strip
still maps bijectively onto the retained futures. -/
theorem ReferenceLaw.unique_futures [Countable ι] (g : ReferenceLaw B q F A μ)
    (hq : ∀ i x, 0 < q i x) :
    ∃ D : Set X, MeasurableSet D ∧ (∀ᵐ x ∂μ, x ∈ D) ∧ D ⊆ futures F A ∧
      (∀ x ∈ D, ∃! i, x ∈ A i) ∧ MapsTo F D D ∧
      (∀ i, MapsTo (B.inverse i) D D) ∧ ∀ i, BijOn F (D ∩ A i) D := by
  let N := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), A i ∩ A j
  have hm : MeasurableSet N := MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => (g.sets i).inter (g.sets j)
  have hn : μ N = 0 := measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun h => g.disjoint h
  let f : Option ι → X → X := fun i => i.elim F B.inverse
  have hf : ∀ i, Measurable (f i) := by rintro (_|i); exact g.future; exact g.inverse i
  have hz : ∀ i s, MeasurableSet s → μ s = 0 → μ (f i ⁻¹' s) = 0 := by
    rintro (_|i) s
    · exact g.pull_null
    · exact g.inverse_null hq i
  obtain ⟨D,hD,hfull,hd,hf'⟩ := invariant_subset f hf hz (futures F A \ N)
    (g.measurable_futures.diff hm) (g.full_futures.and (measure_eq_zero_iff_ae_notMem.mp hn))
  refine ⟨D,hD,hfull,fun _ hx => (hd hx).1,?_,hf' none,fun i => hf' (some i),?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((hd hx).1 0)
    refine ⟨i,hi,fun j hj => by_contra fun h => (hd hx).2 ?_⟩
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨h,hj,hi⟩⟩⟩
  intro i
  refine ⟨fun _ hx => hf' none hx.1,?_,fun x hx =>
    ⟨B.inverse i x,⟨hf' (some i) hx,g.inside i x⟩,g.right i x⟩⟩
  intro x hx z hz' he
  exact (g.left i x hx.2).symm.trans ((congrArg (B.inverse i) he).trans (g.left i z hz'.2))

end Flows.Framework
