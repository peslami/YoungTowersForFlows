module

public import Flows.Framework.Criteria.YoungBox
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # The first-difference metric on retained symbolic pasts

A measurable subset of the sequence space need not be complete in the
inherited metric. The Borel image theorem places its canonical copy
inside its completion without changing that metric.
-/

@[expose] public section
open MeasureTheory Set Function Topology UniformSpace
namespace Flows.Framework.Past
variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace

/-- Contraction by a common head. Each common initial
symbol increases the length of coincidence by one. -/
theorem prepend_contract (i : ι) (a b : ℕ → ι) :
    dist (prepend i a) (prepend i b) ≤ 1/2 * dist a b := by
  by_cases h : a = b
  · simp [h]
  rw [PiNat.dist_eq_of_ne h, ← pow_succ']
  apply PiNat.mem_cylinder_iff_dist_le.mp
  apply PiNat.mem_cylinder_iff.mpr
  intro j hj
  cases j with
  | zero => rfl
  | succ j => exact PiNat.apply_eq_of_lt_firstDiff (x := a) (y := b) (Nat.lt_of_succ_lt_succ hj)

variable [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

/-- Borel metric domain. The restricted first-difference
metric and the induced measurable space have the required Borel and
separability properties. -/
theorem coordinate {A : Set (ℕ → ι)} (ha : MeasurableSet A) (a : A) :
    BorelCoordinate A := by
  let _ : BorelSpace ι := ⟨by
    exact le_antisymm (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
      (fun s _ => s.to_countable.measurableSet)⟩
  refine ⟨inferInstance, inferInstance, ?_, fun x y => PiNat.dist_le_one x.val y.val⟩
  let _ : MeasurableSpace (Completion A) := borel _
  let _ : BorelSpace (Completion A) := ⟨rfl⟩
  let f : A → Completion A := fun x => x
  let g := Function.extend (Subtype.val : A → ℕ → ι) f (fun _ => f a)
  have hg : Measurable g := (MeasurableEmbedding.subtype_coe ha).measurable_extend
    (Completion.continuous_coe A).measurable measurable_const
  have he (x : A) : g x.val = f x := Subtype.val_injective.extend_apply _ _ _
  have hi : InjOn g A := by
    intro x hx y hy h
    rw [show g x = _ from he ⟨x,hx⟩, show g y = _ from he ⟨y,hy⟩] at h
    exact congrArg Subtype.val (Completion.coe_injective A h)
  have hr : range f = g '' A := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u.val,u.property,he u⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,(he ⟨u,hu⟩).symm⟩
  exact hr.symm ▸ ha.image_of_measurable_injOn hg hi

end Flows.Framework.Past
