import Flows.Billiards3D.Transport.EndLocalOrbitPlane

/-! # Regularity of a transverse return -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.History
open Guard
local notation "J" => (E3 × E3) × ℝ
local notation "D" => E2 × ℝ
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a : E2} {d e ε θ L : ℝ} {n : ℕ} {x : D}

/-- Regularity of the transverse branch.
We use the discriminant computation of Billiard3D.Steps.ImageStep,
lemmas contDiffAt_colTime and contDiffAt_flowOne, at order two. -/
theorem transverse {c : E3} {r : ℝ} {y : J} (j : Hit c r y.1)
    (hr : 0 < r) (hi : ⟪y.1.2,j.normal⟫ < 0) (s : ℝ) :
    Smooth (EndLocal.branch c r s) y := by
  obtain ⟨hd,hp⟩ := j.colDisc_pos hr hi
  have hq : ContDiffAt ℝ 2 (fun v : J => v.1.1-c) y :=
    contDiffAt_fst.fst.sub contDiffAt_const
  have hv : ContDiffAt ℝ 2 (fun v : J => v.1.2) y := contDiffAt_fst.snd
  have hd' : ContDiffAt ℝ 2 (fun v : J => colDisc c r v.1) y :=
    ((hq.inner ℝ hv).pow 2).sub ((hv.norm_sq ℝ).mul ((hq.norm_sq ℝ).sub contDiffAt_const))
  have ht : ContDiffAt ℝ 2 (fun v : J => colTime c r v.1) y :=
    ((hq.inner ℝ hv).neg.sub (hd'.sqrt hd.ne')).div (hv.norm_sq ℝ)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))
  have he : ContDiffAt ℝ 2 (fun v : J => colPoint c r v.1) y :=
    contDiffAt_fst.fst.add (ht.smul hv)
  have hn : ContDiffAt ℝ 2 (fun v : J => colNormal c r v.1) y :=
    (contDiffAt_const (c := r⁻¹)).smul (he.sub (contDiffAt_const (c := c)))
  have hu : ContDiffAt ℝ 2 (fun v : J => colVel c r v.1) y :=
    hv.sub ((contDiffAt_const.mul (hv.inner ℝ hn)).smul hn)
  apply of_c2
  exact ((he.add (((ht.add contDiffAt_const).sub ht).smul hu)).prodMk hu).prodMk
    ((contDiffAt_snd.add ht).add contDiffAt_const)

/-- Actual transition along a fixed obstacle.
The tilt and disk parameter vary in an ambient open neighborhood. -/
theorem step (ha : T.Adm P) (hε : 0 < ε) (hgeo : OrbitMargin T P F τ g z d e ε)
    (hu : x.1 ∈ ball z d) (hb : ‖x.2 • a‖ < e)
    {i : Fin T.k} {w : Fin 3 → ℤ}
    (hc : T.IsCol (raw T P F τ g z a n x).1 i w (T.tau1 (raw T P F τ g z a n x).1))
    (hclear : T.ClearOff {(i,w)} (raw T P F τ g z a n x).1
      (T.tau1 (raw T P F τ g z a n x).1))
    (h : Smooth (raw T P F τ g z a n) x) :
    Smooth (raw T P F τ g z a (n+1)) x := by
  refine ((transverse (hit hc) (T.radius_pos _) hc.inner_normal_neg P.sf).comp h).congr ?_
  have htilt : Continuous (fun y : D => ‖y.2 • a‖) := by fun_prop
  filter_upwards [h.1.continuousAt.fst.eventually (eventually_first_col hc hclear),
    continuousAt_fst.eventually (isOpen_ball.mem_nhds hu),
    htilt.continuousAt.eventually (gt_mem_nhds hb)] with y hy huy hby
  obtain ⟨hv,ht,hm⟩ := hgeo y.1 huy _ (le_of_lt hby)
  have hp := (unit F hv).1
  have hs := clear_of_margin hε hm
  have hcol : T.IsCol (raw T P F τ g z a n y).1 i w (T.tau1 (raw T P F τ g z a n y).1) :=
    hy.2.symm ▸ hy.1
  refine (EndLocal.branch_return ha (state_omega ha hp hs ht n) hcol).trans ?_
  exact Prod.ext (state_step ha hp hs ht n).symm rfl

/-- Restriction to a shorter history. -/
theorem retained_mono {m : ℕ} (hm : m ≤ n) :
    retained T P F τ g z a d e θ n ⊆ retained T P F τ g z a d e θ m :=
  fun _ h => ⟨h.1,h.2.1,fun i hi => h.2.2 i (hi.trans_le hm)⟩

end Flows.Billiards3D.Front.Rotation.History
