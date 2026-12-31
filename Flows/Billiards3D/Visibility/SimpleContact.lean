import Flows.Billiards3D.Connectivity.OrbitConnection
/-! # Contacts strictly before the first transverse collision -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
open Curvature Pencil Passage
local notation "X" => E3 × E3
variable {T : Table} {b c : Label T} {m : Fin T.k} {u v w x : X} {s t : ℝ}

def touches (T : Table) (x : X) (t : ℝ) (c : Label T) : Prop :=
  t ∈ Ioo 0 (T.tau1 x) ∧ ‖x.1 + t • x.2 - T.ctr c.1 c.2‖ = T.radius c.1

theorem orthogonal_touch (hx : x ∈ T.MPos) (ht : touches T x t c) :
    ⟪x.2, x.1 + t • x.2 - T.ctr c.1 c.2⟫ = 0 := by
  have ho := Table.M_subset_Omega (Table.MPos_subset_M hx)
  have hp := Table.flow0_mem_Omega ho ht.1.1.le (fun h => ht.1.2.not_ge h.2)
  refine le_antisymm ?_ (hp.2.2 c.1 c.2 ht.2)
  by_contra! hn
  let q := x.1 + t • x.2 - T.ctr c.1 c.2
  let d := ⟪x.2,q⟫
  let r := min d t
  have hr : 0 < r := lt_min hn ht.1.1
  have hr' : r ≤ d := min_le_left _ _
  have hrt : r ≤ t := min_le_right _ _
  have hl := Table.flow0_mem_Omega ho (sub_nonneg.mpr hrt)
    (fun h => (show t-r < T.tau1 x by linarith [ht.1.2]).not_ge h.2)
  have he := Table.mem_config_iff.mp hl.1 c.1 c.2
  change _ ≤ ‖x.1+(t-r) • x.2-T.ctr c.1 c.2‖ at he
  rw [show x.1+(t-r) • x.2-T.ctr c.1 c.2 = q + (-r) • x.2 by
    unfold q; rw [sub_smul,neg_smul]; abel] at he
  have hh := pow_le_pow_left₀ (T.radius_pos _).le he 2
  have hq : ‖q‖ = T.radius c.1 := ht.2
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm x.2 q,norm_smul,hx.1,
    mul_one,Real.norm_eq_abs,sq_abs,hq] at hh
  unfold d at hr'
  nlinarith

def oneTouch (T : Table) (x : X) :=
  ∀ s t : ℝ, ∀ b c : Label T, touches T x s b → touches T x t c → s < t → False

theorem two_touch (hx : x ∈ T.MPos) (_hs : touches T x s b) (ht : touches T x t c)
    (hst : s < t) : ¬ NoMore T (flow0 s x) := by
  intro hn
  have e : (flow0 s x).1 + (t-s) • (flow0 s x).2 = x.1 + t • x.2 := by
    change x.1 + s • x.2 + (t-s) • x.2 = _
    rw [add_assoc,← add_smul,add_sub_cancel]
  exact hn.excludes hx.1 (sub_pos.mpr hst) (b:=c) (by rw [e];exact ht.2)
    (by rw [e];exact orthogonal_touch hx ht)

def turnBack (x : X) : X := (x.1,-x.2)
def before (T : Table) (m : Fin T.k) (x : X) : X :=
  (colPoint (T.ctr m 0) (T.radius m) (turnBack x), x.2)

theorem before_hit (hx : x ∈ T.MPos) (hm : x ∈ T.onO (m,0)) (hs : 0 < s) :
    before T m (flow0 s x) = x ∧ DifferentiableAt ℝ (before T m) (flow0 s x) := by
  obtain ⟨_,i,z,hh,hi⟩ := hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Table.obstacle_unique hh hm)
  let y := turnBack (flow0 s x)
  have e : y.1 + s • y.2 = x.1 := by simp [y,turnBack,flow0]
  have hg : ⟪y.2,(T.radius i)⁻¹ • (y.1+s • y.2-T.ctr i 0)⟫ < 0 := by
    rw [e,real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (T.radius_pos _))
      (by change ⟪-x.2,_⟫ < 0;rw [inner_neg_left];exact neg_neg_of_pos hi)
  let h : Hit (T.ctr i 0) (T.radius i) y := ⟨s,hs.le,by rw [e];exact hm,hg.le⟩
  constructor
  · apply Prod.ext
    · change colPoint (T.ctr i 0) (T.radius i) y = _
      rw [← h.point_eq (T.radius_pos _) (h.colDisc_pos (T.radius_pos _) hg).2]
      exact e
    rfl
  · have hd : DifferentiableAt ℝ turnBack (flow0 s x) := by unfold turnBack; fun_prop
    exact ((h.fderiv_colPoint (T.radius_pos _) hg).1.comp (f:=turnBack) (flow0 s x) hd).prodMk differentiableAt_snd
end Flows.Billiards3D.Section.Polygon.Visibility
end
