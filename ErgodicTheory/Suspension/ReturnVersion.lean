module

public import ErgodicTheory.Suspension.OrbitProjection

/-! # Everywhere invertible representatives

On a common invariant set of full measure the two return maps are exact
inverses and the roof satisfies its lower bound. Extend both maps by
the identity off this set. Raise any smaller roof values to the lower bound.
-/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped Classical
namespace Flows.Framework.Tower

variable {P : Type*} [MeasurableSpace P] {m : Measure P} {f g : P → P}

/-- Invariant core. Retain all forward and backward
iterates of the full-measure conditions. -/
theorem invariant_core (hf : MeasurePreserving f m m) (hg : MeasurePreserving g m m)
    (hl : g ∘ f =ᵐ[m] id) (hr : f ∘ g =ᵐ[m] id) {Q : P → Prop} (hq : ∀ᵐ p ∂m, Q p) :
    ∃ S : Set P, MeasurableSet S ∧ (∀ᵐ p ∂m, p ∈ S) ∧ MapsTo f S S ∧ MapsTo g S S ∧
      ∀ p ∈ S, g (f p) = p ∧ f (g p) = p ∧ Q p := by
  have ha : ∀ᵐ p ∂m, g (f p) = p ∧ f (g p) = p ∧ Q p := hl.and (hr.and hq)
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  let S := ⋂ n : ℕ, (f^[n] ⁻¹' Nᶜ) ∩ (g^[n] ⁻¹' Nᶜ)
  have hs (p : P) (hp : p ∈ S) : g (f p) = p ∧ f (g p) = p ∧ Q p :=
    by_contra fun h => (mem_iInter.mp hp 0).1 (hN h)
  refine ⟨S, MeasurableSet.iInter fun n =>
    ((hf.measurable.iterate n) hm.compl).inter ((hg.measurable.iterate n) hm.compl),
    ?_, ?_, ?_, hs⟩
  · simp only [S, mem_iInter, mem_inter_iff, mem_preimage]
    have he := measure_eq_zero_iff_ae_notMem.mp hn
    exact ae_all_iff.mpr fun n => ((hf.iterate n).quasiMeasurePreserving.ae he).and
      ((hg.iterate n).quasiMeasurePreserving.ae he)
  · intro p hp
    refine mem_iInter.mpr fun n => ⟨(mem_iInter.mp hp (n+1)).1,?_⟩
    cases n with
    | zero => exact (mem_iInter.mp hp 1).1
    | succ n =>
      change g^[n] (g (f p)) ∈ Nᶜ
      rw [(hs p hp).1]
      exact (mem_iInter.mp hp n).2
  · intro p hp
    refine mem_iInter.mpr fun n => ⟨?_,(mem_iInter.mp hp (n+1)).2⟩
    cases n with
    | zero => exact (mem_iInter.mp hp 1).2
    | succ n =>
      change f^[n] (f (g p)) ∈ Nᶜ
      rw [(hs p hp).2.1]
      exact (mem_iInter.mp hp n).1

/-- Invertible return version. The two representatives
agree with the original maps on the same full-measure set. -/
theorem suspension_version (hf : MeasurePreserving f m m) (hg : MeasurePreserving g m m)
    (hl : g ∘ f =ᵐ[m] id) (hr : f ∘ g =ᵐ[m] id)
    {r : P → ℝ} (hm : Measurable r) {c : ℝ} (hc : 0 < c) (hb : ∀ᵐ p ∂m, c ≤ r p) :
    ∃ D : Suspension P, MeasurePreserving D.R m m ∧
      D.R =ᵐ[m] f ∧ D.R.symm =ᵐ[m] g ∧ D.r =ᵐ[m] r ∧ D.c = c := by
  obtain ⟨S,hs,ha,hfS,hgS,he⟩ := invariant_core hf hg hl hr hb
  let R : P ≃ᵐ P := {
    toFun := S.piecewise f id
    invFun := S.piecewise g id
    left_inv := by
      intro p
      by_cases hp : p ∈ S
      · rw [piecewise_eq_of_mem _ _ _ hp, piecewise_eq_of_mem _ _ _ (hfS hp), (he p hp).1]
      · simp [piecewise, hp]
    right_inv := by
      intro p
      by_cases hp : p ∈ S
      · rw [piecewise_eq_of_mem _ _ _ hp, piecewise_eq_of_mem _ _ _ (hgS hp), (he p hp).2.1]
      · simp [piecewise, hp]
    measurable_toFun := hf.measurable.piecewise hs measurable_id
    measurable_invFun := hg.measurable.piecewise hs measurable_id }
  have hR : R =ᵐ[m] f := ha.mono fun _ hp => piecewise_eq_of_mem _ _ _ hp
  refine ⟨⟨R, fun p => max c (r p), measurable_const.max hm, c, hc, fun _ => le_max_left _ _⟩,
    ⟨R.measurable, (Measure.map_congr hR).trans hf.map_eq⟩,hR,?_,?_,rfl⟩
  · exact ha.mono fun _ hp => piecewise_eq_of_mem _ _ _ hp
  · exact hb.mono fun _ hp => max_eq_right hp

end Flows.Framework.Tower
