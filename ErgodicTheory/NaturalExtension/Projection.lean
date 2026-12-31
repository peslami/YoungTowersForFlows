module

public import ErgodicTheory.NaturalExtension.Coding

/-! # The stable projection on the natural extension

The inverse return induces the shift on pasts. This gives a single
measurable domain of full measure on which every shifted past has the
prescribed limit. The forward identity uses invariance of the return.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
namespace Flows.Framework
open Past

variable {ι X Y : Type*} [MeasurableSpace ι] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {B : BranchData X Y ι} {lam : ℝ}

/-- Measurable coding. Take a measurable version of
the limit for one fixed starting point, then vary the starting point. -/
theorem Past.StableContraction.coding [MeasurableSingletonClass ι] [Countable ι]
    (s : StableContraction B lam) {ρ : Measure (ℕ → ι)} {y : Y}
    (h : ∀ᵐ u ∂ρ, ∃ z, Tendsto (fun n => B.prefix (pastWord u n) y) atTop (𝓝 z)) :
    ∃ π : (ℕ → ι) → Y, Measurable π ∧
      ∀ᵐ u ∂ρ, ∀ v, Tendsto (fun n => B.prefix (pastWord u n) v) atTop (𝓝 (π u)) := by
  have hm (n : ℕ) : Measurable fun u => B.prefix (pastWord u n) y := by
    have hw : Measurable fun p : (Fin n → ι) × Y => B.prefix (List.ofFn p.1) y :=
      measurable_from_prod_countable_right fun w => measurable_const (a := B.prefix (List.ofFn w) y)
    exact hw.comp ((word_measurable n).prodMk (measurable_const (a := y)))
  obtain ⟨π, hp, hl⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n => (hm n).aemeasurable) h
  exact ⟨π, hp, hl.mono fun _ hu => s.change_start hu⟩

variable [MeasurableSpace X] [MetricSpace X] {q : ι → X → ℝ} {F : X → X}
    {A : ι → Set X} {ν : Measure X} {ζ : ℝ}

namespace NaturalExtension

omit [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Shift invariance. Forget the future after applying
the inverse return. -/
theorem shift (E : NaturalExtension B q F A ν ζ) : MeasurePreserving tail E.m.snd E.m.snd := by
  have hp : MeasurePreserving Prod.snd E.m E.m.snd := ⟨measurable_snd, rfl⟩
  refine ⟨measurable_tail, ?_⟩
  rw [← hp.map_eq, Measure.map_map measurable_tail measurable_snd]
  exact (hp.comp E.inverse_preserves).map_eq

omit [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Invariant domain. Remove the exceptional set and
all its inverse images under the shift. -/
theorem domain (E : NaturalExtension B q F A ν ζ) {P : (ℕ → ι) → Prop}
    (h : ∀ᵐ u ∂E.m.snd, P u) :
    ∃ D : Set (ℕ → ι), MeasurableSet D ∧ (∀ᵐ u ∂E.m.snd, u ∈ D) ∧
      (∀ u ∈ D, P u) ∧ MapsTo tail D D := by
  obtain ⟨T, ht, hm, he⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨⋂ n : ℕ, tail^[n] ⁻¹' Tᶜ,
    MeasurableSet.iInter fun n => (measurable_tail.iterate n) hm.compl, ?_, ?_, ?_⟩
  · simp only [mem_iInter, mem_preimage]
    exact ae_all_iff.mpr fun n => (E.shift.iterate n).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.mp he)
  · intro u hu
    exact by_contra fun hn => (mem_iInter.mp hu 0) (ht hn)
  · intro u hu
    exact mem_iInter.mpr fun n => mem_iInter.mp hu (n+1)

/-- Stable projection. The return identity holds
almost everywhere for the joint measure. The shift identity holds at
every point of the specified domain. -/
theorem projection [MeasurableSingletonClass ι] [Countable ι]
    (E : NaturalExtension B q F A ν ζ) (s : StableContraction B lam) {y : Y}
    (h : ∀ᵐ u ∂E.m.snd, ∃ z, Tendsto (fun n => B.prefix (pastWord u n) y) atTop (𝓝 z)) :
    ∃ (π : (ℕ → ι) → Y) (D : Set (ℕ → ι)), Measurable π ∧ MeasurableSet D ∧
      (∀ᵐ u ∂E.m.snd, u ∈ D) ∧ MapsTo tail D D ∧
      (∀ u ∈ D, ∀ v, Tendsto (fun n => B.prefix (pastWord u n) v) atTop (𝓝 (π u))) ∧
      (∀ u ∈ D, π u = B.stable (u 0) (π (tail u))) ∧
      ∀ᵐ p ∂E.m, π (prepend (E.label p.1) p.2) = B.stable (E.label p.1) (π p.2) := by
  obtain ⟨π, hp, hl⟩ := s.coding h
  obtain ⟨D, hd, ha, hdlim, ht⟩ := E.domain hl
  refine ⟨π, D, hp, hd, ha, ht, hdlim, ?_, ?_⟩
  · intro u hu
    have he : prepend (u 0) (tail u) = u := by funext n; cases n <;> rfl
    have hw := s.extend (hdlim _ (ht hu) y) (u 0)
    rw [he] at hw
    exact tendsto_nhds_unique (hdlim u hu y) hw
  · have hm : MeasurePreserving Prod.snd E.m E.m.snd := ⟨measurable_snd, rfl⟩
    filter_upwards [hm.quasiMeasurePreserving.ae hl,
      (hm.comp E.preserves).quasiMeasurePreserving.ae hl] with p hu hv
    exact tendsto_nhds_unique (hv y) (s.extend (hu y) (E.label p.1))

end NaturalExtension
end Flows.Framework
