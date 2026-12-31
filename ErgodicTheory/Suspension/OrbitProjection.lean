module

public import ErgodicTheory.Suspension.Suspension

/-! # Projection of the suspension flow

A return relation holding almost everywhere on the section extends
to all real times on a single set of full tower measure. Only the
iterates of the base return require removal of exceptional points.
-/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework.Tower.Suspension
variable {P M : Type*} [MeasurableSpace P] [MeasurableSpace M]
    {D : Suspension P} {m : Measure P} {o : P → ℝ → M}

omit [MeasurableSpace M] in
/-- Projection through forward changes of section.
The relation is applied at the height remaining after one return. -/
theorem project_forward (hR : MeasurePreserving D.R m m)
    (hb : ∀ᵐ p ∂m, ∀ s, o p (D.r p + s) = o (D.R p) s) (n : ℕ) :
    ∀ᵐ p ∂m, ∀ s, uncurry o (D.step^[n] (p,s)) = o p s := by
  induction n with
  | zero => exact Eventually.of_forall fun _ _ => rfl
  | succ n ih =>
    filter_upwards [hb, hR.quasiMeasurePreserving.ae ih] with p h hp
    intro s
    rw [iterate_succ_apply]
    exact (hp (s-D.r p)).trans (by rw [← h, add_sub_cancel])

omit [MeasurableSpace M] in
/-- Projection through backward changes of section.
In the inverse direction the preceding roof is added to the height. -/
theorem project_backward (hR : MeasurePreserving D.R m m)
    (hb : ∀ᵐ p ∂m, ∀ s, o p (D.r p + s) = o (D.R p) s) (n : ℕ) :
    ∀ᵐ p ∂m, ∀ s, uncurry o (D.step.symm^[n] (p,s)) = o p s := by
  have hi := (MeasurePreserving.symm D.R hR).quasiMeasurePreserving
  induction n with
  | zero => exact Eventually.of_forall fun _ _ => rfl
  | succ n ih =>
    filter_upwards [hi.ae hb, hi.ae ih] with p h hp
    intro s
    rw [iterate_succ_apply]
    exact (hp (s+D.r (D.R.symm p))).trans (by rw [add_comm, h, D.R.apply_symm_apply])

omit [MeasurableSpace M] in
/-- Projection after reduction. The countable family
of equalities holds for every height at each retained base point. -/
theorem project_reduce (hR : MeasurePreserving D.R m m)
    (hb : ∀ᵐ p ∂m, ∀ s, o p (D.r p + s) = o (D.R p) s) :
    ∀ᵐ p ∂m, ∀ s, uncurry o (D.reduce (p,s)) = o p s := by
  filter_upwards [ae_all_iff.mpr (project_forward hR hb),
    ae_all_iff.mpr (project_backward hR hb)] with p hf hi
  intro s
  unfold reduce candidate
  split
  · exact hf _ _
  · exact hi _ _

/-- Projection identity at all times. On a single
set of full measure the suspension projects to the given flow. -/
theorem intertwines {ψ : BorelFlow M} (hR : MeasurePreserving D.R m m)
    (ha : ∀ p t s, o p (t+s) = ψ.act t (o p s))
    (hb : ∀ᵐ p ∂m, ∀ s, o p (D.r p + s) = o (D.R p) s) :
    ∀ᵐ x ∂lift m D.r, ∀ t, uncurry o (D.flow.act t x) = ψ.act t (uncurry o x) := by
  have h : ∀ᵐ x ∂(m.prod volume).restrict (region D.r),
      ∀ t, uncurry o (D.flow.act t x) = ψ.act t (uncurry o x) := by
    have he : ∀ᵐ x ∂m.prod (volume : Measure ℝ),
        ∀ s, uncurry o (D.reduce (x.1,s)) = o x.1 s :=
      Measure.quasiMeasurePreserving_fst.ae (project_reduce hR hb)
    filter_upwards [ae_restrict_mem (measurable_region D.measurable),
      ae_restrict_of_ae he] with x hx hp
    intro t
    change uncurry o (D.advance t x) = _
    rw [advance, ite_eq_left hx, move, hp, add_comm, ha]
    rfl
  rw [ae_iff, lift, smul_apply, smul_eq_mul, ae_iff.mp h, mul_zero]

end Flows.Framework.Tower.Suspension
