module

public import Flows.Framework.Suspension.StandardCoordinate

/-! # Inverting the rectangle return

A Borel restriction of full measure is enough to construct a
measurable inverse. Its values elsewhere do not change any of the
iterated identities almost everywhere.
-/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {P Z : Type*} [MeasurableSpace P] [MeasurableSpace Z]

/-- Extension along an injection. On a Borel set
where the first map is injective, the second map can be written
as a measurable function of the first. -/
theorem factor_on_injection [StandardBorelSpace P] [MeasurableSpace.CountablySeparated Z]
    {Y : Type*} [MeasurableSpace Y] {s : Set P} (hs : MeasurableSet s)
    {f : P → Z} (hf : Measurable f) (hi : InjOn f s) {g : P → Y} (hg : Measurable g)
    (hd : Z → Y) (hm : Measurable hd) :
    ∃ u : Z → Y, Measurable u ∧ ∀ p ∈ s, u (f p) = g p := by
  let _ := hs.standardBorel
  have he := (hf.comp (measurable_subtype_coe (p := (· ∈ s)))).measurableEmbedding
    (fun x y h => Subtype.ext (hi x.property y.property h))
  refine ⟨_,he.measurable_extend (hg.comp measurable_subtype_coe) hm,fun p hp => ?_⟩
  exact he.injective.extend_apply _ _ (⟨p,hp⟩ : s)

/-- Inverse on a conull set. Both inverse identities
follow from the left inverse identity and invariance. -/
theorem inverse_return [StandardBorelSpace P] {m : Measure P} {R : P → P}
    (hr : MeasurePreserving R m m) (hi : ∃ s, (∀ᵐ p ∂m, p ∈ s) ∧ InjOn R s) :
    ∃ S : P → P, MeasurePreserving S m m ∧ (∀ᵐ p ∂m, S (R p) = p) ∧
      ∀ᵐ p ∂m, R (S p) = p := by
  obtain ⟨s,hs,hinj⟩ := hi
  let N := toMeasurable m sᶜ
  have hn : m N = 0 := (measure_toMeasurable _).trans (ae_iff.mp hs)
  have hsub : Nᶜ ⊆ s := compl_subset_comm.mp (subset_toMeasurable m sᶜ)
  obtain ⟨S,hm,h⟩ := factor_on_injection (measurableSet_toMeasurable m sᶜ).compl
    hr.measurable (hinj.mono hsub) measurable_id id measurable_id
  have hl : ∀ᵐ p ∂m, S (R p) = p :=
    (measure_eq_zero_iff_ae_notMem.mp hn).mono fun p hp => h p hp
  refine ⟨S,⟨hm,?_⟩,hl,?_⟩
  · have he : m.map (S ∘ R) = m.map id := Measure.map_congr hl
    rwa [Measure.map_map hm hr.measurable |>.symm,hr.map_eq,Measure.map_id] at he
  · have he : MeasurableSet {p | R (S p) = p} :=
      measurableSet_eq_fun (hr.measurable.comp hm) measurable_id
    rw [← hr.map_eq,ae_map_iff hr.measurable.aemeasurable he]
    exact hl.mono fun p hp => congrArg R hp

end Flows.Framework
