import Flows.Billiards3D.Visits.VisitBoth

/-! # VisitLift -/

open Billiard3D Real Set
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
variable {T : Table} {w u : Orbit T} {m : ℕ} {δ D β A r : ℝ}
    {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}

/-- Translate only the comparison orbit. Subtract the
common section offset before comparing the two contacts. -/
theorem near_lift (hT : T.FiniteHorizon)
    (h : dist (w.point S 0) (u.point S 0) < r) :
    ∃ a : Fin 3 → ℤ, separation w (u.translate a) 0 ≤ (2+offset T)*r := by
  have ht := offset_pos hT
  rw [point,point,S.metric _ (w.in_model hT 0) _ (u.in_model hT 0)] at h
  obtain ⟨a,ha⟩ := exists_lt_of_ciInf_lt h
  rw [shifted_distance hT,max_lt_iff] at ha
  refine ⟨a,?_⟩
  rw [separation,norm_sub_rev,norm_sub_rev ((u.translate a).v 0)]
  change ‖w.q 0 - (u.q 0 + lattice a)‖ + ‖dv u w 0‖ ≤ _
  have hq := norm_sub_le (w.q 0 - (u.q 0+lattice a) + offset T • dv u w 0)
    (offset T • dv u w 0)
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hq
  linarith only [hq,ha.1,ha.2,mul_le_mul_of_nonneg_left ha.2.le ht.le]

/-- The same lattice translation realizes agreement at
every collision in the tested interval. -/
theorem Uniform.projected (H : Uniform T δ D) (hT : T.FiniteHorizon)
    (h : w.Good β (m+1)) (ha : w.angles m ≤ A^m) (hr : w.rev.angles m ≤ A^m)
    (hd : (2+offset T)*r < δ)
    (ht : 8*D^2*((16*D^2*A)^m*(5*D*((2+offset T)*r))) < exp (-β*((m:ℝ)+1))^2)
    (hq : dist (w.point S 0) (u.point S 0) < r) :
    Agree w u (Icc (-(m:ℤ)) m) := by
  obtain ⟨a,hx⟩ := near_lift hT hq
  have hb := ball_of_near (u := u.translate a) (w := w) (i := 0) H.sep
    ((le_add_of_nonneg_right (norm_nonneg _)).trans_lt (hx.trans_lt hd))
  exact (H.both hb.symm h ha hr hx ht).trans (u.translate_agree a _).symm

end Flows.Billiards3D.Section.Orbit
