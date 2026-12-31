import Billiard3D.Setting.SingularMeasure
import Flows.Billiards3D.Geometry.Orbit
import Flows.Billiards3D.Geometry.Offset

/-! # Bilateral -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

/-- The section of transverse outgoing collisions is Borel. -/
theorem section_meas (T : Table) : MeasurableSet T.MPos := by
  unfold MPos
  simp only [ofPred_and,ofPred_exists]
  refine (measurableSet_eq_fun (by fun_prop) measurable_const).inter ?_
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun z => ?_
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
    (measurableSet_lt measurable_const (by fun_prop))

variable {T : Table}

/-- Concatenate forward collisions with the reverse
of the collisions starting from the reflected reverse velocity. -/
def bilateral (T : Table) (x : E3 × E3) : ℤ → E3 × E3
  | .ofNat n => T.F^[n] x
  | .negSucc n => T.star (T.F^[n+1] (T.star x))

/-- Regular lift. -/
theorem regular_lift (hT : T.FiniteHorizon) {x : E3 × E3} (hx : x ∈ T.MPos)
    (ha : ∀ m, T.Fwd m x) (hb : ∀ m, T.Fwd m (T.star x)) :
    ∃ w : Orbit T, w.col 0 = x := by
  have hm (n : ℕ) := iterate_mem_MPos hT (star_mem_MPos hx) n
  have hc (n : ℕ) := hasCol_M hT (MPos_subset_M (hm n))
  have ho (i) : bilateral T x i ∈ T.MPos := by
    cases i with
    | ofNat n => exact iterate_mem_MPos hT hx n
    | negSucc n => exact star_mem_MPos (hm (n+1))
  refine ⟨⟨bilateral T x,ho,fun i => hasCol_M hT (MPos_subset_M (ho i)),?_,?_⟩,rfl⟩
  · intro i
    cases i with
    | ofNat n => exact ha (n+1) n (by omega)
    | negSucc n =>
      rw [bilateral,Function.iterate_succ_apply']
      exact noTang_star_F (hm n) (hc n) (hb (n+1) n (by omega))
  intro i
  cases i with
  | ofNat n => exact (Function.iterate_succ_apply' T.F n x).symm
  | negSucc n =>
    rw [bilateral,Function.iterate_succ_apply',(F_star_F (hm n) (hc n)).2.2]
    cases n with
    | zero => exact star_star (MPos_subset_M hx)
    | succ n => rfl

/-- For Lemma 19.1. Almost every collision admits a regular bilateral lift. -/
theorem ae_orbit (hT : T.FiniteHorizon) : ∀ᵐ x ∂T.mu, ∃ w : Orbit T, w.col 0 = x := by
  have hs := offset_pos hT
  have hb := offset_separation hT
  have h := ae_fwd hT hb hs (by linarith)
  filter_upwards [ae_mu,h,measurePreserving_star.quasiMeasurePreserving.ae h] with x hx h₁ h₂
  exact regular_lift hT hx h₁ h₂

end Flows.Billiards3D.Section
