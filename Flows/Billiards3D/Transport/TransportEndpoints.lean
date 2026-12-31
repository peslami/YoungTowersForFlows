import Flows.Billiards3D.Transport.TransportInterior

/-! # Endpoint estimates from the signed transport -/

open Billiard3D MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
variable {C δ e : ℝ} {z a : E2} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}

variable {G : E2 × ℝ → ℝ → ℝ}

/-- Endpoint error controlled by the signed reading. -/
theorem seed_error (h : Kernels z δ e C m ψ κ) (hd : 0 < δ) (hc : 0 ≤ C)
    (ha : ‖a‖ ≤ e) (he : e ≤ 1) (hk : ContDiff ℝ 1 κ)
    (hm : Measurable (Function.uncurry G)) (hG : ∀ p s, |G p s| ≤ 1) :
    |sliceRead m κ G 1 - sliceRead m κ G 0| ≤
      |read (diskLabels z δ) (seed δ z a m κ) G| + 4*C^2*Real.pi*e := by
  have hi := (seed_bounds h hd hc ha he hk).1
  have hj := (tested hi hm hG).integral_prod_left
  have hb := interior_bound h hd hc ha hk hG
  rw [seed_read h hd hj]
  let x := sliceRead m κ G 1 - sliceRead m κ G 0
  let y := read (interiorLabels z δ) (seed δ z a m κ) G
  have hx := abs_sub (x+y) y
  rw [add_sub_cancel_right] at hx
  exact hx.trans (add_le_add le_rfl hb)

end Flows.Billiards3D.Front.Rotation.Transport
