module

public import ErgodicTheory.NaturalExtension.Extension

/-! # The natural extension of the return map

The preceding strip is read directly from the past. In the other time
direction we select a strip measurably from the future. Almost every
future belongs to a unique strip, so this choice does not affect either
inverse identity.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory

namespace Flows.Framework
variable {ι X Y : Type*} {B : BranchData X Y ι} {q : ι → X → ℝ}
  {F : X → X} {A : ι → Set X}

/-- Forward return. Prepend the strip occupied by
the current future to the sequence of pasts. -/
def Past.forward (F : X → X) (label : X → ι) (p : X × (ℕ → ι)) : X × (ℕ → ι) :=
  (F p.1,Past.prepend (label p.1) p.2)

variable [MeasurableSpace X] {ν : Measure X} [Countable ι]

/-- Almost everywhere uniqueness. The exceptional set
includes all pairwise intersections and the uncovered futures. -/
theorem StripLaw.unique (g : StripLaw B q F A ν) :
    ∀ᵐ x ∂ν, ∃! i, x ∈ A i := by
  have hd : ∀ᵐ x ∂ν, ∀ i j : ι, x ∈ A i → x ∈ A j → i = j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ _ => he
    exact (measure_eq_zero_iff_ae_notMem.mp (g.disjoint he)).mono
      fun _ h hi hj => False.elim (h ⟨hi,hj⟩)
  apply (g.cover.and hd).mono
  rintro x ⟨hx,hu⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact ⟨i,hi,fun j hj => hu j i hj hi⟩

variable [MeasurableSpace ι] [Nonempty ι]

/-- Measurable strip choice. The chosen enumeration
need not be injective. Off the covered set the choice is immaterial. -/
theorem StripLaw.select (g : StripLaw B q F A ν) :
    ∃ label : X → ι, Measurable label ∧ ∀ᵐ x ∂ν, x ∈ A (label x) := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat ι
  let P (x : X) (n : ℕ) := x ∈ A (e n) ∨ x ∉ ⋃ i, A i
  have hall (x : X) : ∃ n, P x n := by
    by_cases h : x ∈ ⋃ i, A i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨n,rfl⟩ := he i
      exact ⟨n,.inl hi⟩
    exact ⟨0,.inr h⟩
  have hp (n : ℕ) : MeasurableSet {x | P x n} :=
    (g.sets _).union (MeasurableSet.iUnion g.sets).compl
  exact ⟨fun x => e (Nat.find (hall x)),(measurable_of_countable e).comp
    (measurable_find hall hp),g.cover.mono fun x hx => (Nat.find_spec (hall x)).resolve_right
      (not_not.mpr hx)⟩

omit [Countable ι] [Nonempty ι] in
/-- Measurable forward map. The zeroth coordinate of
the new past is the strip label, followed by the old past. -/
theorem Past.measurable_forward {label : X → ι} (hf : Measurable F)
    (hl : Measurable label) : Measurable (forward F label) := by
  apply (hf.comp measurable_fst).prodMk
  apply Measurable.of_eval
  rintro (_ | n)
  · exact hl.comp measurable_fst
  · exact (measurable_pi_apply n).comp measurable_snd

variable [MeasurableSingletonClass ι] [IsFiniteMeasure ν] {K : X → Measure (ℕ → ι)}

open Past in
/-- Natural extension identities. The inverse laws hold
almost everywhere with respect to the joint measure. Both time directions
preserve that measure. -/
theorem StripLaw.extension (g : StripLaw B q F A ν) (h : CylinderMass B q K)
    {label : X → ι} (hl : Measurable label) (hs : ∀ᵐ x ∂ν, x ∈ A (label x)) :
    let m := ν ⊗ₘ h.kernel g
    (backward B ∘ forward F label =ᵐ[m] id) ∧
    (forward F label ∘ backward B =ᵐ[m] id) ∧
    MeasurePreserving (backward B) m m ∧ MeasurePreserving (forward F label) m m := by
  intro m
  have hb : MeasurePreserving (backward B) m m := h.backward_preserves g
  have hf := measurable_forward g.invariant.measurable hl
  have hm : MeasurePreserving Prod.fst m ν :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have hr : forward F label ∘ backward B =ᵐ[m] id := by
    apply ((hm.comp hb).quasiMeasurePreserving.ae (hs.and g.unique)).mono
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    have he : label (B.inverse (u 0) x) = u 0 := hu.unique hx (g.inside _ _)
    change (F (B.inverse (u 0) x),prepend (label (B.inverse (u 0) x)) (tail u)) = (x,u)
    rw [g.right,he]
    congr 1
    funext n
    cases n <;> rfl
  refine ⟨?_,hr,hb,⟨hf,?_⟩⟩
  · apply (hm.quasiMeasurePreserving.ae hs).mono
    rintro ⟨x,u⟩ hx
    change (B.inverse (label x) (F x),tail (prepend (label x) u)) = (x,u)
    rw [g.left _ _ hx]
    rfl
  · calc
      m.map (forward F label) = (m.map (backward B)).map (forward F label) :=
        congrArg (Measure.map (forward F label)) hb.map_eq.symm
      _ = m := by rw [Measure.map_map hf hb.measurable,Measure.map_congr hr,Measure.map_id]

end Flows.Framework
