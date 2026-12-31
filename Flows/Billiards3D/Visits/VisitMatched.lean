import Flows.Billiards3D.Visits.VisitTravel

/-! # VisitMatched -/

open Billiard3D Set Real
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {w u : Orbit T} {i : ℕ} {t r L : ℝ}

/-- Compare the two free flights at different times,
using the translation determined by their common itinerary. -/
theorem two_lines (h : Agree w u (Ici 0)) (i : ℕ) (ht : 0 ≤ t) (hl : t ≤ L) (r : ℝ) :
    ∃ a, dist (flow0 t (u.col i)) (tshift a (flow0 r (w.col i))) ≤
      ‖dq w u i‖ + (1+L)*‖dv w u i‖ + |t-r| := by
  obtain ⟨a,ha⟩ := h.positions
  refine ⟨a,?_⟩
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  change max ‖u.q i + t • u.v i - (w.q i + r • w.v i + lattice a)‖ ‖dv w u i‖ ≤ _
  refine max_le ?_ ?_
  · have he : u.q i + t • u.v i - (w.q i + r • w.v i + lattice a) =
        dq w u i + t • dv w u i + (t-r) • w.v i := by
      rw [ha i (by simp),dv,smul_sub,sub_smul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_smul,norm_smul,w.v_unit,mul_one,norm_eq_abs,norm_eq_abs,abs_of_nonneg ht]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by linarith only [hl] : t ≤ 1+L) (norm_nonneg _))) le_rfl
  exact (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (ht.trans hl) :
    1 ≤ 1+L)).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _)))

/-- Lift the two shifted observations when their
collision indices agree. -/
theorem compare_travel (hT : T.FiniteHorizon) (S : Projection T M) (d : Control T)
    (h : Agree w u (Ici 0)) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hu : offset T+t ∈ Ico (u.elapsed i) (u.elapsed (i+1)))
    (hw : offset T+r ∈ Ico (w.elapsed i) (w.elapsed (i+1))) :
    dist (S.project (T.flow t (u.atSection 0))) (S.project (T.flow r (w.atSection 0))) ≤
      ‖dq w u i‖ + (1+d.L)*‖dv w u i‖ + |t-r-(u.elapsed i-w.elapsed i)| := by
  have hin (z : Orbit T) {s : ℝ} (hs : 0 ≤ s) :
      T.flow s (z.atSection 0) ∈ T.config ×ˢ Metric.sphere (0:E3) 1 := by
    have ho := Table.flow_mem_Omega (Table.sigma_subset_Omega
      (offset_pos hT).le (z.on_section 0)) hs
    exact ⟨ho.1,by rw [Metric.mem_sphere,dist_zero_right]; exact ho.2.1⟩
  have h₁ := hu.2
  rw [elapsed_succ] at h₁
  have h₂ : offset T+t-u.elapsed i ≤ d.L := by linarith only [h₁,d.upper u i]
  obtain ⟨a,ha⟩ := two_lines h i (sub_nonneg.mpr hu.1) h₂ (offset T+r-w.elapsed i)
  rw [S.metric _ (hin u ht) _ (hin w hr)]
  refine (ciInf_le ⟨0,Set.forall_mem_range.mpr (fun _ => dist_nonneg)⟩ a).trans ?_
  rw [travel hT ht hu,travel hT hr hw]
  rwa [show t-r-(u.elapsed i-w.elapsed i) =
    offset T+t-u.elapsed i-(offset T+r-w.elapsed i) by ring]

end Flows.Billiards3D.Section.Orbit
