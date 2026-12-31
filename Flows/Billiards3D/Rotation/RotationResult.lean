import Flows.Billiards3D.Rotation.RotationReady

/-! # Ready pairs and tangency estimates for rotations of a plane patch -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {T : Table} {P : Params} {h L : ℝ}

/-- Incoming patch.
Arrival times are counted from the front after the advance.
The source cone is imposed on the original, unadvanced leaf. -/
structure Incoming (T : Table) (P : Params) (h L : ℝ) (F : Plane) (τ : E2 → ℝ)
    (g : E2 → E2) (z : E2) (d : ℝ) (i : Fin T.k) (w : Fin 3 → ℤ) : Prop where
  regular : Regular (ball z d) τ g L
  early : ∀ u ∈ ball z d, |τ u| ≤ h/2
  cone : LocalCone P.aplus (3/4*P.sf)
    ((fun u => (source F τ g h u,velocity F g 0 u)) '' ball z d)
  contact : ∀ u ∈ ball z d, ∃ (q : E3) (t : ℝ),
    ‖q-T.ctr i w‖ = T.radius i ∧ 0 ≤ ⟪q-T.ctr i w,velocity F g 0 u⟫ ∧
    t ∈ Icc (P.sf+h) (5*P.sf/4) ∧ F.Q u = q+(t+τ u) • velocity F g 0 u

/-- Uniform parametrization of the rotated fronts.
The constants are independent of the plane, center, collision
history and proximity to grazing at the preceding contact. -/
theorem rotated_with_surface (hT : T.Adm P) (hr : room P h) (hl : 0 ≤ L) :
    ∃ R ε K B : ℝ, 1 < R ∧ 0 < ε ∧ 0 ≤ K ∧ 0 < B ∧
    ∀ (F : Plane) (τ : E2 → ℝ) (g : E2 → E2) (z a : E2) (r : ℝ)
      (i : Fin T.k) (w : Fin 3 → ℤ),
      0 < r → r ≤ ε → ‖a‖ ≤ ε →
      Incoming T P h L F τ g z (R*r) i w →
      let p := velocity F g a
      let q := front F τ g z a
      R*r ≤ 1 ∧ Surface P q p z (R*r) (expansion P (2*h+1)) ∧
      Realized T P q p z (R*r) r K B ∧
      ∀ u ∈ ball z r,
        (∀ s ∈ Icc (-P.sf) (2*P.sf), ∀ j y,
          T.radius j + ε ≤ ‖q u+s • p u-T.ctr j y‖) ∧
        -tanS (T.ctr i w) (F.Q u,p u) < -P.sf/2 ∧
        ∀ j y, -P.sf/2 ≤ -tanS (T.ctr j y) (F.Q u,p u) →
          |tanH (T.ctr j y) (T.radius j) (F.Q u,p u)| ≤ ε →
          2*P.sf < -tanS (T.ctr j y) (F.Q u,p u) := by
  have hh := hr.1
  let U := 2*h+1
  have hU : 0 ≤ U := by unfold U; positivity
  obtain ⟨δ,hδ,hc⟩ := uniform_cone hr hU
  obtain ⟨η,hη,hm⟩ := margins hT hh hr.2.1
  obtain ⟨R,e,K,B,hR,he,hK,hB,hpair⟩ := realize T P hU hl
  have hR' : 0 < R := zero_lt_one.trans hR
  let ε := min (min δ η) (min (min (e/2) (1/4)) (1/(12*(1+L)*R)))
  have hε : 0 < ε := by unfold ε; positivity
  have h₀ : ε ≤ min (min δ η) (min (min (e/2) (1/4)) (1/(12*(1+L)*R))) := le_rfl
  simp only [le_min_iff] at h₀
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅⟩ := h₀
  refine ⟨R,ε,K,B,hR,hε,hK,hB,?_⟩
  intro F τ g z a r i w hpos hs ha H p q
  have hd : 0 < R*r := by positivity
  have hsmall := (le_div_iff₀ (by positivity : 0 < 12*(1+L)*R)).mp (hs.trans h₅)
  have hsize : R*r ≤ 1 := by linarith [mul_nonneg hl hd.le]
  have hLip : L*(R*r) ≤ 1/12 := by linarith
  have hu (u) (hx : u ∈ ball z (R*r)) : ‖u-z‖ ≤ R*r := by
    rw [← dist_eq_norm]; exact (mem_ball.mp hx).le
  have hx (u) (hx : u ∈ ball z (R*r)) := (hu u hx).trans hsize
  have ha' := ha.trans h₄
  have ht (u) (h' : u ∈ ball z (R*r)) : |τ u+h| ≤ U := by
    unfold U
    exact (abs_add_le _ _).trans (by rw [abs_of_pos hh]; linarith [H.early u h'])
  have hcone := hc F g τ _ z a (convex_ball _ _) H.regular.small H.regular.grad ht hx
    H.cone (ha.trans h₁)
  have htime (u) (h' : u ∈ ball z (R*r)) : |time τ z a u| ≤ U := by
    unfold time U
    refine (abs_add_le _ _).trans (le_trans (add_le_add (H.early u h') (abs_real_inner_le_norm _ _)) ?_)
    linarith [mul_le_of_le_one_right (norm_nonneg a) (hx u h')]
  have hsurf := rotated_surface hd hU ha' H.regular.small
    (fun u h' => (H.regular.gap h' (mem_ball_self hd)).trans
      ((mul_le_mul_of_nonneg_left (hu u h') hl).trans hLip))
    H.regular.grad H.regular.smooth htime hcone
  have hgeo (u) (h' : u ∈ ball z (R*r)) :
      ‖p u‖ = 1 ∧ Clear T P (q u,p u) ∧
      (∀ s ∈ Icc (-P.sf) (2*P.sf), ∀ j y, T.radius j + η ≤ ‖q u+s • p u-T.ctr j y‖) ∧
      -tanS (T.ctr i w) (F.Q u,p u) < -P.sf/2 ∧
      ∀ j y, -P.sf/2 ≤ -tanS (T.ctr j y) (F.Q u,p u) →
        |tanH (T.ctr j y) (T.radius j) (F.Q u,p u)| ≤ η →
        2*P.sf < -tanS (T.ctr j y) (F.Q u,p u) := by
    obtain ⟨x,t,hq,ho,ht',hq'⟩ := H.contact u h'
    exact hm i w x (velocity F g 0 u) F τ g a z u t hq
      (unit F (inside (H.regular.small u h') (a:=0) (by norm_num))).1 ho ht' (H.early _ h')
      (hx _ h') (H.regular.small _ h') hq' rfl (ha.trans h₂)
  refine ⟨hsize,hsurf,hpair F τ g z a r ⟨hpos,by linarith⟩ ha' H.regular htime hsurf
    (fun u h' => (hgeo u h').2.1),?_⟩
  intro u h'
  obtain ⟨_,_,hf,hp,hg⟩ := hgeo u (ball_subset_ball (le_mul_of_one_le_left hpos.le hR.le) h')
  exact ⟨fun s hs j y => (add_le_add_right h₂ _).trans (hf s hs j y),hp,
    fun j y hs hd => hg j y hs (hd.trans h₂)⟩

/-- Uniform rotated fronts.
The constants are independent of the plane, center, collision
history and proximity to grazing at the preceding contact. -/
theorem rotated (hT : T.Adm P) (hr : room P h) (hl : 0 ≤ L) :
    ∃ R ε K B : ℝ, 1 < R ∧ 0 < ε ∧ 0 ≤ K ∧ 0 < B ∧
    ∀ (F : Plane) (τ : E2 → ℝ) (g : E2 → E2) (z a : E2) (r : ℝ)
      (i : Fin T.k) (w : Fin 3 → ℤ),
      0 < r → r ≤ ε → ‖a‖ ≤ ε →
      Incoming T P h L F τ g z (R*r) i w →
      let p := velocity F g a
      let q := front F τ g z a
      Realized T P q p z (R*r) r K B ∧
      ∀ u ∈ ball z r,
        (∀ s ∈ Icc (-P.sf) (2*P.sf), ∀ j y,
          T.radius j + ε ≤ ‖q u+s • p u-T.ctr j y‖) ∧
        -tanS (T.ctr i w) (F.Q u,p u) < -P.sf/2 ∧
        ∀ j y, -P.sf/2 ≤ -tanS (T.ctr j y) (F.Q u,p u) →
          |tanH (T.ctr j y) (T.radius j) (F.Q u,p u)| ≤ ε →
          2*P.sf < -tanS (T.ctr j y) (F.Q u,p u) := by
  obtain ⟨R,ε,K,B,hR,he,hK,hB,H⟩ := rotated_with_surface hT hr hl
  exact ⟨R,ε,K,B,hR,he,hK,hB,fun F τ g z a r i w hp hs ha h =>
    (H F τ g z a r i w hp hs ha h).2.2⟩

end Flows.Billiards3D.Front.Rotation
