import Flows.Billiards3D.Endpoints.Bilateral
import Flows.Billiards3D.Flow.Action

/-! # Borel -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Motion

variable {T : Table} {x y : E3 × E3} {s t : ℝ}

open Flows.Billiards3D.Section (section_meas)

/-- The reflected and straight formulas are measurable on their pieces. -/
theorem rev_meas (T : Table) : Measurable (rev T) := by
  classical
  exact measurable_star.piecewise (section_meas T) (measurable_fst.prodMk measurable_snd.neg)

/-- Positive motion is jointly measurable, including the collision graph.
-/
theorem flow_meas (T : Table) : Measurable (Function.uncurry T.flow) := by
  let S := {p : ℝ × (E3 × E3) | T.ColBy p.2 p.1}
  let R := fun p : ℝ × (E3 × E3) => (p.1 - T.tau1 p.2,T.post p.2)
  have hs : MeasurableSet S := (measurable_snd (measurableSet_hasCol (T := T))).inter
    (measurableSet_le (measurable_tau1.comp measurable_snd) measurable_fst)
  have hr : Measurable R := (measurable_fst.sub (measurable_tau1.comp measurable_snd)).prodMk
    (measurable_F.comp measurable_snd)
  have h₀ : Measurable (fun p : ℝ × (E3 × E3) => flow0 p.1 p.2) := by unfold flow0; fun_prop
  have hm (n : ℕ) : MeasurableSet {p : ℝ × (E3 × E3) | T.Settled n p.1 p.2} := by
    induction n with
    | zero => exact hs.compl
    | succ n ih =>
      have he : {p : ℝ × (E3 × E3) | T.Settled (n+1) p.1 p.2} =
          Sᶜ ∪ R ⁻¹' {p : ℝ × (E3 × E3) | T.Settled n p.1 p.2} := by
        ext p
        simp [Settled,S,R,imp_iff_not_or]
      rw [he]
      exact hs.compl.union (hr ih)
  have hg (n : ℕ) : Measurable (fun p : ℝ × (E3 × E3) => T.flowN n p.1 p.2) := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      classical
      have he : (fun p : ℝ × (E3 × E3) => T.flowN (n+1) p.1 p.2) =
          S.piecewise ((fun p : ℝ × (E3 × E3) => T.flowN n p.1 p.2) ∘ R) (fun p => flow0 p.1 p.2) := by
        funext p
        by_cases h : T.ColBy p.2 p.1 <;> simp [S,R,piecewise,flowN,h]
      rw [he]
      exact (ih.comp hr).piecewise hs h₀
  refine measurable_of_pieces hm hg measurable_snd (fun _ _ h => flow_eq_flowN h) ?_
  intro p hp
  have h : ¬ ∃ n, T.Settled n p.1 p.2 := not_exists.mpr hp
  exact dite_eq_right h

/-- Joint measurability on all signed times. -/
theorem act_meas (T : Table) : Measurable (Function.uncurry (act T)) := by
  have h : Measurable (fun p : ℝ × (E3 × E3) => (-p.1,rev T p.2)) :=
    measurable_fst.neg.prodMk ((rev_meas T).comp measurable_snd)
  exact (flow_meas T).piecewise (measurableSet_le measurable_const measurable_fst)
    ((rev_meas T).comp ((flow_meas T).comp h))

/-- The outgoing domain is Borel, including tangencies. -/
theorem omega_meas (T : Table) : MeasurableSet T.Omega := by
  unfold Omega
  simp only [ofPred_and, ofPred_forall, imp_iff_not_or, ofPred_or]
  refine (measurable_fst (isOpen_interior.isClosed_compl.measurableSet)).inter ?_
  refine (measurableSet_eq_fun (by fun_prop) measurable_const).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun z => ?_
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl.union
    (measurableSet_le measurable_const (by fun_prop))

end Flows.Billiards3D.Motion
