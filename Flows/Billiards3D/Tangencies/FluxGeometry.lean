import Flows.Billiards3D.Tangencies.FluxEvent
import Flows.Billiards3D.Exchange.Trigger

/-! # Signed tests on the actual flight
Adapted from Exchange.Cover.next_ball and Exchange.Trigger.near_ball.
-/
open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {w : Orbit T} {s : ℝ}
local notation "X" => E3 × E3

open Table
variable (w : Orbit T) (i : ℤ)

theorem signed_start :
    tanH (T.ctr (w.ball i).1 (w.ball i).2) (w.radius i) (w.col i) =
      -(w.radius i ^ 2 * w.cosine i ^ 2) := by
  have h : tanS (T.ctr (w.ball i).1 (w.ball i).2) (w.col i) = w.radius i * w.cosine i := by
    rw [tanS,real_inner_comm,Orbit.cosine,Orbit.normal,real_inner_smul_right,
      ← mul_assoc,mul_inv_cancel₀ (w.radius_pos i).ne',one_mul]
    rfl
  rw [tanH_eq (w.v_unit i),h]
  change ‖w.radial i‖^2 - _ - _ = _
  rw [w.radial_norm]
  ring

theorem signed_finish :
    tanH (T.ctr (w.ball (i+1)).1 (w.ball (i+1)).2) (w.radius (i+1)) (w.col i) =
      -(w.radius (i+1) ^ 2 * w.cosine (i+1) ^ 2) := by
  let o := T.ctr (w.ball (i+1)).1 (w.ball (i+1)).2
  have hv : ‖(w.col i).2‖ = 1 := w.v_unit _
  have hx : (flow0 (w.length i) (w.col i)).1 = w.q (i+1) := (w.flight i).symm
  have e : tanS o (w.col i) + w.length i = -(w.radius (i+1)*w.cosine (i+1)) := by
    rw [← tanS_flow0 hv,tanS,hx,real_inner_comm]
    have he := w.incoming_cosine i
    rw [Orbit.normal,real_inner_smul_right,← div_eq_inv_mul,
      div_eq_iff (w.radius_pos _).ne'] at he
    change ⟪w.v i,w.radial (i+1)⟫ = _
    rw [he,neg_mul,mul_comm]
  have ht := Cutoff.line_sq hv o (w.radius (i+1)) (w.length i)
  have ho : ‖w.q (i+1) - o‖ = w.radius (i+1) := w.radial_norm _
  rw [hx,ho,sub_neg_eq_add,add_comm (w.length i),e,neg_sq,mul_pow] at ht
  change tanH o _ _ = _
  linarith only [ht]

/-- For third obstacles the perpendicular foot belongs to the open leg,
and the signed line test is the actual squared clearance excess there. -/
theorem signed_third {c : TableConst} (hc : T.IsConst c)
    (hs : s ≤ c.sf ^ 2) (b : Label T) (hb : b ≠ w.ball i) (hb' : b ≠ w.ball (i+1))
    {t : ℝ} (ht : t ∈ Icc 0 (w.length i))
    (he : ‖w.q i + t • w.v i - T.ctr b.1 b.2‖^2 - T.radius b.1^2 < s) :
    let o := T.ctr b.1 b.2
    let r := T.radius b.1
    let u := -tanS o (w.col i)
    u ∈ Ioo c.sf (w.length i) ∧
    ‖w.q i + u • w.v i - o‖^2 - r^2 = tanH o r (w.col i) ∧
    0 ≤ tanH o r (w.col i) ∧ tanH o r (w.col i) < s := by
  dsimp only
  have hy := M_subset_Omega (MPos_subset_M (w.outgoing i))
  have hL := Cutoff.gap w (i+1) hc hb'
  rw [w.flight i] at hL
  have ht' : ‖(flow0 t (w.col i)).1 - T.ctr b.1 b.2‖ < T.radius b.1 + c.sf := by
    change ‖w.q i + t • w.v i - T.ctr b.1 b.2‖ < _
    nlinarith only [he,hs,mul_pos (T.radius_pos b.1) c.sf_pos,T.radius_pos b.1,c.sf_pos]
  have hi := Cutoff.line_sq hy.2.1 (T.ctr b.1 b.2) (T.radius b.1)
  have h0 := hi 0
  simp only [flow0,zero_smul,add_zero,zero_sub,neg_neg] at h0
  have h1 := pow_le_pow_left₀ (add_nonneg (T.radius_pos b.1).le (by have := c.sf_pos; positivity))
    (Cutoff.gap w i hc hb) 2
  have h2 := pow_le_pow_left₀ (add_nonneg (T.radius_pos b.1).le (by have := c.sf_pos; positivity)) hL 2
  have h3 := pow_lt_pow_left₀ ht' (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [hi] at h3
  change (T.radius b.1 + 4*c.sf)^2 ≤ ‖(w.col i).1 - _‖^2 at h1
  rw [h0,← neg_sq (tanS _ _)] at h1
  change (T.radius b.1 + 4*c.sf)^2 ≤ ‖(flow0 (w.length i) (w.col i)).1 - _‖^2 at h2
  rw [hi] at h2
  obtain ⟨hu,hu'⟩ := Cutoff.foot_inside (T.radius_pos _) c.sf_pos le_rfl ht h1 h2 h3 c.sf_pos
  have hm := flow0_mem_Omega hy (c.sf_pos.trans hu).le (fun hh => hu'.not_ge hh.2)
  have h4 := pow_le_pow_left₀ (T.radius_pos _).le (mem_config_iff.mp hm.1 b.1 b.2) 2
  rw [hi,sub_self] at h4
  refine ⟨⟨hu,hu'⟩,?_,by linarith only [h4],?_⟩
  · change ‖(flow0 _ (w.col i)).1 - _‖^2 - _ = _
    rw [hi,sub_self]; ring
  · change ‖(flow0 t (w.col i)).1 - _‖^2 - _ < s at he
    rw [hi] at he
    linarith only [he,sq_nonneg (t - (-tanS (T.ctr b.1 b.2) (w.col i)))]

end Flows.Billiards3D.Section.Polygon
end
