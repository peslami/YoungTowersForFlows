module

public import Flows.Framework.Replacement.HeightCrossing

/-! # Integer changes of origin on the full height axis -/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework.Tower.Suspension
variable {P : Type*} [MeasurableSpace P] (D : Suspension P)
noncomputable section

/-- Coordinates at the indexed origin.
Positive indices move the origin forward, subtracting return times. -/
def atOrigin (i : ℤ) : P × ℝ → P × ℝ :=
  ⇑((D.step.toEquiv : Equiv.Perm (P × ℝ)) ^ i)

/-- Composition. Changes of origin add their indices. -/
theorem origin_add (i j : ℤ) (z : P × ℝ) :
    D.atOrigin (i+j) z = D.atOrigin i (D.atOrigin j z) := by
  simp only [atOrigin,zpow_add,Equiv.Perm.mul_apply]

/-- Next origin. Apply one forward step. -/
theorem origin_next (i : ℤ) (z : P × ℝ) :
    D.atOrigin (i+1) z = D.step (D.atOrigin i z) := by
  rw [add_comm,D.origin_add]
  simp [atOrigin]

/-- Inverse coordinates. Opposite indices cancel. -/
theorem origin_cancel (i : ℤ) (z : P × ℝ) :
    D.atOrigin (-i) (D.atOrigin i z) = z := by
  rw [← D.origin_add,neg_add_cancel]
  simp [atOrigin]

/-- Measurability. Both directions are measurable. -/
theorem measurable_origin (i : ℤ) : Measurable (D.atOrigin i) := by
  cases i with
  | ofNat n =>
    simp only [atOrigin,Int.ofNat_eq_natCast,zpow_natCast,Equiv.Perm.coe_pow]
    exact D.step.measurable.iterate n
  | negSucc n =>
    rw [show Int.negSucc n = -((↑(n+1 : ℕ)) : ℤ) by omega]
    simp only [atOrigin,zpow_neg,zpow_natCast,← inv_pow,Equiv.Perm.coe_pow]
    exact D.step.symm.measurable.iterate _

variable {m : Measure P} [SFinite m]

/-- Product measure. Each step translates Lebesgue
measure by the negative roof at the fixed departure point. -/
theorem origin_preserves (hR : MeasurePreserving D.R m m) (i : ℤ) :
    MeasurePreserving (D.atOrigin i) (m.prod volume) (m.prod volume) := by
  have hs : MeasurePreserving D.step (m.prod volume) (m.prod volume) :=
    hR.skew_product (g := fun p t => t - D.r p)
      (measurable_snd.sub (D.measurable.comp measurable_fst))
      (Eventually.of_forall fun p => (measurePreserving_sub_right volume (D.r p)).map_eq)
  cases i with
  | ofNat n =>
    simp only [atOrigin,Int.ofNat_eq_natCast,zpow_natCast,Equiv.Perm.coe_pow]
    exact hs.iterate _
  | negSucc n =>
    rw [show Int.negSucc n = -((↑(n+1 : ℕ)) : ℤ) by omega]
    simp only [atOrigin,zpow_neg,zpow_natCast,← inv_pow,Equiv.Perm.coe_pow]
    exact (hs.symm D.step).iterate _

end
end Flows.Framework.Tower.Suspension
