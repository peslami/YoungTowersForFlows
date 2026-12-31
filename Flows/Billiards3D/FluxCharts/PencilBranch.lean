import Flows.Billiards3D.FluxCharts.PencilSmooth
import Flows.Billiards3D.FluxCharts.ChartFlux

/-! # Uniform gradient in the original four coordinates -/
open Billiard3D Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "X" => E3 × E3
variable {x v : X} {n p q y : E3} {r t l : ℝ}

open ChartFlux
variable {F G : Frame} {z : Plane × Plane} {u : Plane} {a c : E3} {ρ : ℝ} {b : Bool} {w : Walls}

def caps (F G : Frame) (z : Plane × Plane) := (cap F z.1,cap G z.2)

def start (F G : Frame) (a : E3) (ρ : ℝ) (b : Bool) := initial a ρ b ∘ caps F G

def sheet (F G : Frame) (a : E3) (ρ : ℝ) (b : Bool) (w : Walls) (c : E3) (r : ℝ) :=
  (tanH c r ∘ route w) ∘ start F G a ρ b

theorem start_future : start F G a ρ false z = pair F G a ρ z := rfl

theorem start_past (hr : 0 < ρ) : start F G a ρ true z = starAt a ρ (pair F G a ρ z) :=
  sign_star a hr _ _

theorem start_unit : ‖(start F G a ρ b z).2‖ = 1 :=
  (sign_norm b (cap_unit F _) _).trans (cap_unit G _)

theorem cap_smooth (F : Frame) (u : Plane) : ContDiffAt ℝ 1 (cap F) u :=
  (chart_smooth (p := F.v) (y := F.lift u)
    (norm_pos_iff.mp (zero_lt_one.trans_le (len F u)))).comp u
      (F.lift.toContinuousLinearMap.contDiff.contDiffAt)

theorem cap_inverse (hu : ‖u‖ ≤ 1) (hq : ‖q‖ = 1) (ho : ⟪q,cap G u⟫ = 0) :
    ∃ v : Plane, ‖v‖ ≤ 6 ∧ fderiv ℝ (cap G) u v = q := by
  have hp : ⟪G.lift u,G.v⟫ = 0 := (real_inner_comm G.v _).trans (G.normal _)
  obtain ⟨v,hv,hb,hd⟩ := chart_inverse G.unit hp (by rwa [G.lift_norm]) hq ho
  have hv' : G.lift (G.project v) = v := (G.lift_project v).trans (perp_fixed hv)
  refine ⟨G.project v, by rwa [← G.lift_norm,hv'],?_⟩
  have hg := (chart_smooth (chart_ne G.unit hp)).differentiableAt one_ne_zero
  have ht := hg.hasFDerivAt.comp u G.lift.toContinuousLinearMap.hasFDerivAt
  change HasFDerivAt (cap G) _ u at ht
  rw [ht.fderiv]
  change fderiv ℝ (chart G.v) (G.lift u) (G.lift (G.project v)) = _
  rw [hv',hd]

theorem caps_smooth (F G : Frame) (z : Plane × Plane) : ContDiffAt ℝ 1 (caps F G) z :=
  ((cap_smooth F _).comp z contDiffAt_fst).prodMk ((cap_smooth G _).comp z contDiffAt_snd)

theorem start_smooth (F G : Frame) (a : E3) (ρ : ℝ) (b : Bool) (z : Plane × Plane) :
    ContDiffAt ℝ 1 (start F G a ρ b) z :=
  (initial_smooth a ρ b).contDiffAt.comp z (caps_smooth F G z)

theorem start_deriv (F G : Frame) (a : E3) (ρ : ℝ) (b : Bool) (z : Plane × Plane)
    (v : Plane) : fderiv ℝ (start F G a ρ b) z (0,v) =
      (0,sign b (cap F z.1) (fderiv ℝ (cap G) z.2 v)) := by
  have ha := ((cap_smooth F z.1).differentiableAt one_ne_zero).hasFDerivAt.comp z
    (hasFDerivAt_fst (p := z))
  have hb := ((cap_smooth G z.2).differentiableAt one_ne_zero).hasFDerivAt.comp z
    (hasFDerivAt_snd (p := z))
  have hc := ha.prodMk hb
  change HasFDerivAt (caps F G) _ z at hc
  rw [start,fderiv_comp _ ((initial_smooth a ρ b).differentiable one_ne_zero _) hc.differentiableAt,
    hc.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ (initial a ρ b) (cap F z.1,cap G z.2)
    (fderiv ℝ (cap F) z.1 0,fderiv ℝ (cap G) z.2 v) = _
  rw [map_zero,initial_deriv]

theorem sheet_gradient (hz : ‖z.2‖ ≤ 1) (hl : 0 < l)
    (h : Regular l w (start F G a ρ b z))
    (ht : l ≤ -tanS c (route w (start F G a ρ b z))) (hr : 0 < r)
    (hg : sheet F G a ρ b w c r z = 0) :
    ContDiffAt ℝ 1 (sheet F G a ρ b w c r) z ∧
      ∃ v : Plane, ‖v‖ ≤ 6 ∧ 2*l*r ≤ fderiv ℝ (sheet F G a ρ b w c r) z (0,v) := by
  have hs := start_smooth F G a ρ b z
  have hh := h.smooth_test c r
  obtain ⟨y,hy,hn,hd⟩ := h.angular hl start_unit ht hr hg
  have hu := cap_unit F z.1
  obtain ⟨v,hv,he⟩ := cap_inverse (G := G) hz ((sign_norm b hu y).trans hn)
    ((sign_adjoint b _ _ _).trans hy)
  refine ⟨hh.comp z hs,v,hv,?_⟩
  rw [sheet,fderiv_comp _ (hh.differentiableAt one_ne_zero) (hs.differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply,start_deriv,he,sign_twice b hu]
  exact hd

end Flows.Billiards3D.Section.Polygon.Pencil
end
