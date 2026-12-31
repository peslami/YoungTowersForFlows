module

public import Flows.Framework.Profiles.PastSums
public import Flows.Framework.Towers.BlockReturns

/-! # Exponential moments of forward roof sums -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section

/-- Change of starting point. Read the preceding
stable sum forward from the earliest departure. -/
theorem preceding_forward (n : ℕ) (p : X × (ℕ → ι)) :
    preceding (T := T) n p = elapsed T.F T.B.timeS n ((backward T.B)^[n] p).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold preceding at ih ⊢
    rw [elapsed_last, iterate_succ_apply', elapsed, ih]
    simp only [backward,T.strips.right,add_comm]

/-- Forward roof moment.
The iterated inverse return preserves the joint measure and
projection onto the future gives the original base measure. -/
theorem forward_moment {a : ℝ} {n : ℕ} {D : ℝ≥0∞} (h : ∀ x, V.moment a n x ≤ D) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a * elapsed T.F T.B.timeS n x)) ∂T.ν) ≤ D := by
  have hf : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have hp := hf.comp (V.E.inverse_preserves.iterate n)
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (a * elapsed T.F T.B.timeS n x))) :=
    (measurable_const.mul (measurable_elapsed T.strips.invariant.measurable T.timeS n)).exp.ennreal_ofReal
  rw [← hp.map_eq,lintegral_map hm hp.measurable]
  simpa only [preceding_forward,comp_apply] using V.joint_moment h

end
end Realization
end YoungStructure
end Flows.Framework
