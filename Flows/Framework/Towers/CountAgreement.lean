module

public import ErgodicTheory.Suspension.PartialReturn
public import Flows.Framework.NaturalExtension.FlowExtension

/-! # Agreement of return counts

First compare partial returns pointwise, without a measure. Then
compare with the invertible suspension on one set of full measure for
all return indices and all nonnegative times.
-/

@[expose] public section
open Set Function Filter MeasureTheory
namespace Flows.Framework
open scoped Classical
open Tower
variable {X : Type*}

namespace Tower.PartialReturn

/-- Independence from representatives. Agreement on
the departure set suffices even at a final uncovered arrival. -/
theorem compare {D E : PartialReturn X} (hd : D.domain = E.domain)
    (hf : EqOn D.F E.F D.domain) (hr : EqOn D.r E.r D.domain)
    (x : X) {t : ℝ} (ht : 0 ≤ t) : D.count x t ≤ E.count x t := by
  have h := (D.greatest x ht).1
  have he (j : ℕ) (hj : j ≤ D.count x t) : D.F^[j] x = E.F^[j] x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply', iterate_succ_apply', hf (h.1 j hj), ih (Nat.le_of_succ_le hj)]
  apply (E.le_count x ht _).mpr
  refine ⟨fun j hj => ?_, le_trans (le_of_eq ?_) h.2⟩
  · rw [← hd, ← he j hj.le]
    exact h.1 j hj
  · rw [elapsed_eq,elapsed_eq]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [← he j hj'.le, hr (h.1 j hj')]

/-- Equality of counts. The lower bounds used to
establish finiteness may differ. -/
theorem congr {D E : PartialReturn X} (hd : D.domain = E.domain)
    (hf : EqOn D.F E.F D.domain) (hr : EqOn D.r E.r D.domain)
    (x : X) {t : ℝ} (ht : 0 ≤ t) : D.count x t = E.count x t :=
  le_antisymm (compare hd hf hr x ht)
    (compare hd.symm (hd ▸ hf.symm) (hd ▸ hr.symm) x ht)

/-- Joint measurability. Each definedness test
requires only finitely many preimages of the departure set. -/
theorem measurable_count [MeasurableSpace X] (D : PartialReturn X)
    (hf : Measurable D.F) (hr : Measurable D.r) (hd : MeasurableSet D.domain) :
    Measurable (uncurry D.count) := by
  apply measurable_find (p := fun a : X × ℝ => fun n => ¬ D.completed a.1 a.2 (n+1))
    (fun a => D.stop a.1 a.2)
  intro n
  have hv : MeasurableSet {a : X × ℝ | D.valid a.1 (n+1)} := by
    simp only [valid, ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      ((hf.iterate j).comp measurable_fst) hd
  exact (hv.inter (measurableSet_le
    ((measurable_elapsed hf hr (n+1)).comp measurable_fst) measurable_snd)).compl

variable {P : Type*} [MeasurableSpace P]

/-- Projection of successive returns. Retain every
forward iterate of the three compatibility conditions. -/
theorem agreement (D : PartialReturn X) (S : Suspension P) {m : Measure P}
    (hS : MeasurePreserving S.R m m) (π : P → X)
    (hF : ∀ᵐ p ∂m, π (S.R p) = D.F (π p)) (hr : ∀ᵐ p ∂m, S.r p = D.r (π p))
    (hd : ∀ᵐ p ∂m, π p ∈ D.domain) :
    ∀ᵐ p ∂m, ∀ t : ℝ, 0 ≤ t → S.count p t = D.count (π p) t := by
  have hw := ae_all_iff.mpr fun j : ℕ =>
    (hS.iterate j).quasiMeasurePreserving.ae (hF.and (hr.and hd))
  filter_upwards [hw] with p hp
  have he (j : ℕ) : π (S.R^[j] p) = D.F^[j] (π p) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', iterate_succ_apply', (hp j).1, ih]
  have hv (n : ℕ) : D.valid (π p) n := by
    intro j _
    rw [← he j]
    exact (hp j).2.2
  have ht (n : ℕ) : elapsed S.R S.r n p = elapsed D.F D.r n (π p) := by
    rw [elapsed_eq, elapsed_eq]
    exact Finset.sum_congr rfl fun j _ => (hp j).2.1.trans (congrArg D.r (he j))
  intro t h
  apply le_antisymm
  · apply (D.le_count _ h _).mpr
    exact ⟨hv _, (ht _).symm.le.trans ((S.le_count _ h _).mp le_rfl)⟩
  · exact (S.le_count _ h _).mpr ((ht _).le.trans (D.greatest _ h).1.2)

end Tower.PartialReturn
end Flows.Framework
