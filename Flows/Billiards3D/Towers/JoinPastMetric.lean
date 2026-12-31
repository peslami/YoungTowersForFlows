import Flows.Billiards3D.Towers.JoinPastClock

/-! # Compare readings in the same flight, using the section metric -/

open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
open Motion

variable {T : Table} {w u : Orbit T} {a b s t r : ℝ} {i : ℤ}

/-- Difference along two free flights.
Each time is measured from its outgoing collision, while the two initial
states in the right hand side are both on the shifted section. -/
theorem past_distance (hT : T.FiniteHorizon) (d : Control T)
    (hs : 0 ≤ s) (hs' : s < u.length i) (hr : 0 ≤ r) (hr' : r < w.length i) :
    dist (project hT (flow0 s (u.col i))) (project hT (flow0 r (w.col i))) ≤
      (1+d.L+offset T)*dist (u.point (periodic hT) i) (w.point (periodic hT) i) + |s-r| := by
  have hn (z : Orbit T) {t : ℝ} (ht : 0 ≤ t) (ht' : t < z.length i) :
      flow0 t (z.col i) ∈ physical T :=
    physical_omega (Table.flow0_mem_Omega
      (Table.M_subset_Omega (Table.MPos_subset_M (z.outgoing i))) ht (fun h => ht'.not_ge h.2))
  have ho := offset_pos hT
  have hl := d.upper_pos
  have hp : 0 < 1+d.L+offset T := by positivity
  rw [project_dist hT _ (hn u hs hs') _ (hn w hr hr'),point,point,(periodic hT).metric
    _ (u.in_model hT i) _ (w.in_model hT i),← sub_le_iff_le_add,← div_le_iff₀' hp]
  apply le_ciInf
  intro k
  rw [div_le_iff₀' hp,sub_le_iff_le_add,shifted_distance hT]
  refine (ciInf_le ⟨0,Set.forall_mem_range.mpr (fun _ => dist_nonneg)⟩ k).trans ?_
  let x := u.q i - (w.q i + lattice k) + offset T • dv w u i
  let m := max ‖x‖ ‖dv w u i‖
  have hx : ‖x‖ ≤ m := le_max_left _ _
  have hy : ‖dv w u i‖ ≤ m := le_max_right _ _
  have hm : 0 ≤ m := (norm_nonneg _).trans hx
  have ht : |s-offset T| ≤ d.L+offset T :=
    abs_le.mpr ⟨by linarith only [hs,hl],by linarith only [hs',d.upper u i,ho]⟩
  have hj := mul_le_mul ht hy (norm_nonneg _) (by positivity)
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  change max ‖u.q i+s • u.v i-(w.q i+r • w.v i+lattice k)‖ ‖dv w u i‖ ≤
    (1+d.L+offset T)*m + |s-r|
  refine max_le ?_ (hy.trans ((le_mul_of_one_le_left hm (by linarith only [hl,ho] :
    1 ≤ 1+d.L+offset T)).trans (le_add_of_nonneg_right (abs_nonneg _))))
  have he : u.q i+s • u.v i-(w.q i+r • w.v i+lattice k) =
      x+(s-offset T) • dv w u i+(s-r) • w.v i := by
    unfold x dv
    rw [smul_sub,smul_sub,sub_smul,sub_smul,sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,w.v_unit,mul_one,norm_eq_abs,norm_eq_abs]
  linarith only [hx,hj]

/-- The interior of a past flight.
At each collision delete the interval with radius given by the alignment tail. -/
theorem past_interior {R : ℕ → ℝ} {n : ℕ}
    (hs : s ∈ Ico (w.pastClock a t (n+1)) (w.pastClock a t n))
    (h : ∀ j, |u.pastClock b t j - w.pastClock a t j| ≤ R j)
    (h₁ : s ∉ Icc (w.pastClock a t n - R n) (w.pastClock a t n + R n))
    (h₂ : s ∉ Icc (w.pastClock a t (n+1) - R (n+1)) (w.pastClock a t (n+1) + R (n+1))) :
    s ∈ Ico (u.pastClock b t (n+1)) (u.pastClock b t n) := by
  have hu := abs_le.mp (h n)
  have hv := abs_le.mp (h (n+1))
  have hp := (abs_nonneg _).trans (h n)
  have hq := (abs_nonneg _).trans (h (n+1))
  constructor
  · by_contra! he
    exact h₂ ⟨by linarith only [hs.1,hq],by linarith only [hv.2,he]⟩
  by_contra! he
  exact h₁ ⟨by linarith only [hu.1,he],by linarith only [hs.2,hp]⟩

end Flows.Billiards3D.Section.Orbit
