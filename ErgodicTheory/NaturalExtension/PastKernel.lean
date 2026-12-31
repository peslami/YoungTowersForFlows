module

public import ErgodicTheory.NaturalExtension.PastLaw

/-! # Measurable dependence of cylinder measures

A cylinder computation yields measurability in the future and the
identity for removing the most recent symbol. The latter identity will
give invariance of the natural extension.
-/

@[expose] public section
open MeasureTheory Set Filter PiNat
open scoped ENNReal

namespace Flows.Framework.Past

variable {ι X Y : Type*}

/-- Prepending a strip. The most recent strip is
placed at index zero. -/
def prepend (i : ι) (u : ℕ → ι) : ℕ → ι
  | 0 => i
  | n+1 => u n

/-- Cylinder with a prescribed head. The remaining
conditions concern only the shifted sequence. -/
theorem cylinder_prepend (i : ι) (u : ℕ → ι) (n : ℕ) :
    tail ⁻¹' (cylinder u n) ∩ {v | v 0 = i} = cylinder (prepend i u) (n+1) := by
  ext v
  constructor
  · rintro ⟨hv,hi⟩ (_ | j) hj
    · exact hi
    · exact hv j (Nat.lt_of_succ_lt_succ hj)
  · intro h
    exact ⟨fun j hj => h (j+1) (Nat.succ_lt_succ hj),h 0 (Nat.succ_pos n)⟩

/-- Head of a word. Prepending a symbol to a sequence
prepends the same symbol to each finite prefix. -/
theorem word_prepend (i : ι) (u : ℕ → ι) (n : ℕ) :
    pastWord (prepend i u) (n+1) = i :: pastWord u n := by
  unfold pastWord
  rw [List.ofFn_succ]
  rfl

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [Nonempty ι]
    {B : BranchData X Y ι} {q : ι → X → ℝ} {K : X → Measure (ℕ → ι)}

omit [Countable ι] [MeasurableSingletonClass ι] in
/-- Total mass. The empty prefix has weight one. -/
theorem CylinderMass.mass (h : CylinderMass B q K) (x : X) : K x univ = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have he := h x (fun _ => i) 0
  rw [cylinder_zero] at he
  exact he.trans ENNReal.ofReal_one

/-- Measurable family. The cylinder test extends to the
whole product measurable space by complements and disjoint unions. -/
theorem CylinderMass.measurable [MeasurableSpace X] (h : CylinderMass B q K)
    (hf : ∀ i, Measurable (B.inverse i)) (hq : ∀ i, Measurable (q i)) :
    Measurable K := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  refine MeasurableSpace.induction_on_inter (C := fun t _ => Measurable fun x => K x t)
    generate cylinders_inter ?_ ?_ ?_ ?_ s hs
  · simp
  · intro s hs
    obtain ⟨u,n,rfl⟩ := hs
    simp_rw [h _ u n]
    exact (weight_measurable B q hf hq _).ennreal_ofReal
  · intro s hs ih
    have he (x : X) : K x sᶜ = 1 - K x s := by
      let hfin : IsFiniteMeasure (K x) := ⟨by rw [h.mass]; exact ENNReal.one_lt_top⟩
      rw [measure_compl hs (measure_ne_top _ _), h.mass]
    simp_rw [he]
    exact measurable_const.sub ih
  · intro f hd hf ih
    simp_rw [measure_iUnion hd hf]
    exact Measurable.tsum ih

/-- Removing the most recent strip. The measure of
the remaining pasts is evaluated at the corresponding inverse image. -/
theorem CylinderMass.remove_head (h : CylinderMass B q K)
    (hq : ∀ i x, 0 < q i x) (x : X) (i : ι) :
    ((K x).restrict {v | v 0 = i}).map tail =
      ENNReal.ofReal (q i x) • K (B.inverse i x) := by
  let hfin : IsFiniteMeasure (K x) := ⟨by rw [h.mass]; exact ENNReal.one_lt_top⟩
  apply measure_ext
  intro u n
  rw [Measure.map_apply measurable_tail (measurable_cylinder u n),
    Measure.restrict_apply (measurable_tail (measurable_cylinder u n)),
    cylinder_prepend, h _ _ _, word_prepend, weight, ENNReal.ofReal_mul (hq i x).le,
    smul_apply, h _ _ _, smul_eq_mul]

end Flows.Framework.Past
