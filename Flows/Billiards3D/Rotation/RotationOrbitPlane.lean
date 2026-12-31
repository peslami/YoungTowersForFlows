import Flows.Billiards3D.Rotation.RotationOrbit
import Flows.Billiards3D.Rotation.SweepFlight

/-! # The first section after departure from the plane -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}
variable {q p : E3} {s t : ℝ}

/-- All intermediate points are physical states. -/
theorem Clear.omega (hc : Clear T P (q,p)) (hp : ‖p‖ = 1) (ht : |t| ≤ P.sf) :
    (q+t • p,p) ∈ T.Omega := by
  have he : ClearSegment T q p P.sf := hc
  exact ⟨fun h => he.free ht (interior_subset h),hp,
    fun i w hw => ((hc t ht i w).ne hw.symm).elim⟩

/-- Agreement of the next reflection.
The change of the starting height can have either sign. -/
theorem Clear.post (hc : Clear T P (q,p)) (ha : T.Adm P)
    (hp : ‖p‖ = 1) (hs : |s| ≤ P.sf) (ht : |t| ≤ P.sf) :
    T.post (q+s • p,p) = T.post (q+t • p,p) := by
  have H (v w : ℝ) (hv : |v| ≤ P.sf) (hw : |w| ≤ P.sf) (hle : v ≤ w) :
      T.post (q+w • p,p) = T.post (q+v • p,p) := by
    have hn : ¬T.ColBy (q+v • p,p) (w-v) := by
      rw [not_colBy_iff]
      intro i y b hb
      by_contra! h
      have he := hc (v+b) (abs_le.mpr ⟨(abs_le.mp hv).1.trans
        (le_add_of_nonneg_right hb.1.le),by linarith [(abs_le.mp hw).2]⟩) i y
      rw [add_smul,← add_assoc] at he
      exact he.ne hb.2.1.symm
    have he : flow0 (w-v) (q+v • p,p) = (q+w • p,p) :=
      Prod.ext (show q+v • p+(w-v) • p = q+w • p by module) rfl
    rw [← he,post_flow0 (sub_nonneg.mpr hle) hn (ha.const.flight _ (hc.omega hp hv)).1]
  exact (le_total s t).elim (fun h => (H s t hs ht h).symm) (H t s ht hs)

/-- The preceding section gives the same next reflection.
A last transverse impact exists on every clear trajectory. -/
theorem Clear.previous_post (hc : Clear T P (q,p)) (ha : T.Adm P) (hp : ‖p‖ = 1) :
    T.post (T.piFlat P.sf (q,p)) = T.post (q,p) := by
  have hz : |(0:ℝ)| ≤ P.sf := by simpa using P.sf_pos.le
  have hq : (q,p) ∈ T.Omega := by simpa using hc.omega hp hz
  have hn : ¬ T.ColNow (q,p) := by
    rintro ⟨i,w,hi,_⟩
    have hi' := hc 0 hz i w
    simp only [zero_smul,add_zero] at hi'
    exact hi'.ne' hi
  have hr : ∀ i y b, T.IsCol (q,-p) i y b → P.sf ≤ b := by
    intro i y b hb
    by_contra! h
    have he := hc (-b) (by rw [abs_neg,abs_of_pos hb.1]; exact h.le) i y
    rw [neg_smul,← smul_neg] at he
    exact he.ne' hb.2.1
  obtain ⟨w,b,hw⟩ := exists_pastAt ha hq hn hr
  rw [hw.piFlat_eq P.sf_pos,hw.eq,
    post_flow0 P.sf_pos.le (fun h => hw.free (h.mono hw.le)) (ha.hasCol hw.mem),
    post_flow0 (P.sf_pos.le.trans hw.le) hw.free (ha.hasCol hw.mem)]

/-- Every state transition, including the first. -/
theorem state_step (ha : T.Adm P) (hp : ‖velocity F g a u‖ = 1)
    (hc : Clear T P (front F τ g z a u,velocity F g a u)) (ht : |time τ z a u| ≤ P.sf)
    (n : ℕ) :
    state T P F τ g z a u (n+1) = T.Fb P.sf (state T P F τ g z a u n) := by
  simp only [state, Nat.succ_ne_zero, ↓reduceIte, sectionAt, Function.comp_apply,
    Function.iterate_succ_apply']
  split
  · subst n
    have hz : |(0:ℝ)| ≤ P.sf := by simpa using P.sf_pos.le
    have he := hc.post ha hp hz ht
    rw [zero_smul,add_zero,show front F τ g z a u + time τ z a u • velocity F g a u = F.Q u
      from sub_add_cancel _ _] at he
    exact congrArg (T.flow P.sf) ((hc.previous_post ha hp).trans he)
  · rfl

end Flows.Billiards3D.Front.Rotation
