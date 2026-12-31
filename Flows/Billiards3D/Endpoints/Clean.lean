import Billiard3D.Setting.NearTangency
import Flows.Billiards3D.Endpoints.Bilateral
import Flows.Billiards3D.Geometry.Offset

/-! # Clean -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}



/-- Test a collision and its reflected reverse one
flight at a time for tangencies. -/
def forwardClear (T : Table) (x : E3 × E3) :=
  ∀ n : ℕ, T.F^[n] x ∈ T.MPos ∧ T.NoTang (T.F^[n] x)
/-- Clear both. -/
def clearBoth (T : Table) := {x | forwardClear T x ∧ forwardClear T (T.star x)}

/-- Clear meas. -/
theorem clear_meas (hT : T.FiniteHorizon) : MeasurableSet (clearBoth T) := by
  have hs := offset_pos hT
  have hb := offset_separation hT
  have hl := offset_lt hT
  have he : {x | x ∈ T.MPos ∧ T.NoTang x} =
      T.MPos ∩ (flow0 (offset T) ⁻¹' T.Sing (offset T) (-1))ᶜ := by
    ext x
    simp only [mem_ofPred_eq,mem_inter_iff,mem_compl_iff,mem_preimage]
    refine and_congr_right fun hx => ?_
    have hm := MPos_subset_M hx
    rw [mem_sing_neg_one hT hb hs hl,hb.noTang_flow0 hs hl hm (hasCol_M hT hm),
      and_iff_right (hb.flow0_mem_sigma hl hm),not_not]
  have hf : MeasurableSet {x | x ∈ T.MPos ∧ T.NoTang x} := by
    rw [he]
    exact (section_meas T).inter (((sing_closed hT hb hs hl (-1)).measurableSet.preimage
      (by unfold flow0; fun_prop)).compl)
  have h : MeasurableSet {x | forwardClear T x} := by
    unfold forwardClear
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => hf.preimage (measurable_F.iterate n)
  exact h.inter (h.preimage measurable_star)

/-- Clear shift. -/
theorem clear_shift {v : Fin 3 → ℤ} {x : E3 × E3} :
    tshift v x ∈ clearBoth T ↔ x ∈ clearBoth T := by
  have e (y : E3 × E3) : forwardClear T (tshift v y) ↔ forwardClear T y := by
    simp only [forwardClear,iterate_F_tshift,mem_MPos_tshift,noTang_tshift]
  simp only [clearBoth,mem_ofPred_eq,e]
  refine and_congr_right fun hx => ?_
  rw [star_tshift (MPos_subset_M (show x ∈ T.MPos from (hx 0).1)),e]

/-- Orbit clear. -/
theorem orbit_clear (w : Orbit T) : w.col 0 ∈ clearBoth T := by
  have hf (n : ℕ) : T.F^[n] (w.col 0) = w.col n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,w.step,Nat.cast_succ]
  have hb (n : ℕ) : T.F^[n] (T.star (w.col 0)) = T.star (w.col (-(n:ℤ))) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he := (F_star_F (w.outgoing (-(n:ℤ)-1)) (w.hit _)).2.2
      rw [w.step,sub_add_cancel] at he
      rw [Function.iterate_succ_apply',ih,he,Nat.cast_succ,neg_add,sub_eq_add_neg]
  constructor
  · intro n
    rw [hf]
    exact ⟨w.outgoing _,w.clear _⟩
  intro n
  rw [hb]
  have he := noTang_star_F (w.outgoing (-(n:ℤ)-1)) (w.hit _) (w.clear _)
  rw [w.step,sub_add_cancel] at he
  exact ⟨star_mem_MPos (w.outgoing _),he⟩

/-- Clear iff. -/
theorem clear_iff (hT : T.FiniteHorizon) (x : E3 × E3) :
    x ∈ clearBoth T ↔ ∃ w : Orbit T, w.col 0 = x := by
  refine ⟨fun h => regular_lift hT (h.1 0).1 (fun _ n _ => (h.1 n).2)
    (fun _ n _ => (h.2 n).2),?_⟩
  rintro ⟨w,rfl⟩
  exact orbit_clear w

end Flows.Billiards3D.Section
