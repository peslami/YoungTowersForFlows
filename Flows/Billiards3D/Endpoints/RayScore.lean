import Flows.Billiards3D.Endpoints.Shots

/-! # A lower bound on changes of the terminal position -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

/-- The score for a fixed initial position.
Keep the difference of the two outgoing velocities at the terminal
collision. After division by the squared increment the bound still
detects changes of the initial velocity. -/
theorem terminal_score (hT : T.FiniteHorizon) (hn : 0 < n)
    (hv : (q,v) ∈ passage z (-(n:ℤ)) (n+n)) (hw : (q,w) ∈ passage z (-(n:ℤ)) (n+n)) :
    let g := shoot z (-(n:ℤ)) (n+n)
    4 * offset T * ‖v-w‖^2 ≤ ⟪(g (q,v)).1 - (g (q,w)).1,(g (q,v)).2 - (g (q,w)).2⟫ := by
  let a := record T n (q,v)
  let b := record T n (q,w)
  have ha : Segment (some n) T z a := record_segment hT hv
  have hb : Segment (some n) T z b := record_segment hT hw
  have hl : Leg (some n) (-(n:ℤ)) := by
    refine ⟨inside_left n,?_⟩
    rintro _ h
    cases h
    omega
  have hm := ha.antitone hb hl.2 (inside_right n) (by omega)
  have h₁ := ha.loss hb hl
  have h₂ := offset_le (Table.MPos_subset_M (ha.outgoing _ hl.1)) (ha.hit _ hl)
  have h₃ := offset_le (Table.MPos_subset_M (hb.outgoing _ hl.1)) (hb.hit _ hl)
  have h₄ : 4 * offset T * ‖(a (-(n:ℤ))).2-(b (-(n:ℤ))).2‖^2 ≤
      score a b (-(n:ℤ)) - score a b n :=
    (mul_le_mul_of_nonneg_right (by linarith only [h₂,h₃]) (sq_nonneg _)).trans
      (h₁.trans (sub_le_sub_left hm _))
  dsimp only
  rw [(shoot_eq hT hv).1,(shoot_eq hT hw).1]
  simpa only [score,a,b,record_start,record_end,sub_self,inner_zero_left,neg_zero,
    zero_sub,neg_neg] using h₄

/-- Nondegeneracy along a differentiable family of rays.
If the derivative of the terminal position vanishes then so does the
derivative of the initial direction. -/
theorem terminal_direction (hT : T.FiniteHorizon) (hn : 0 < n)
    {u : ℝ → E3} {a : E3} (hu : HasDerivAt u a 0)
    (hp : ∀ᶠ t in 𝓝 (0:ℝ), (q,u t) ∈ passage z (-(n:ℤ)) (n+n))
    (hd : HasDerivAt (fun t => target z n q (u t)) 0 0) : a = 0 := by
  let g := shoot z (-(n:ℤ)) (n+n)
  let f (t : ℝ) := g (q,u t)
  have hf : DifferentiableAt ℝ f 0 :=
    ((shoot_eq hT hp.self_of_nhds).2.differentiableAt one_ne_zero).comp 0
      ((differentiableAt_const q).prodMk hu.differentiableAt)
  have hm := hf.snd.hasDerivAt
  have he : 4 * offset T * ‖a‖^2 ≤ ⟪(0:E3),deriv (fun t => (f t).2) 0⟫ := by
    refine le_of_tendsto_of_tendsto
      (tendsto_const_nhds.mul (hu.tendsto_slope_zero.norm.pow 2))
      (hd.tendsto_slope_zero.inner hm.tendsto_slope_zero) ?_
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with t ht
    simp only [zero_add,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_left,real_inner_smul_right]
    have hh := terminal_score hT hn ht hp.self_of_nhds
    dsimp only [target,f,g] at *
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t⁻¹)]
  rw [inner_zero_left] at he
  by_contra h
  exact (mul_pos (mul_pos (by norm_num) (offset_pos hT))
    (sq_pos_of_pos (norm_pos_iff.mpr h))).not_ge he

end Flows.Billiards3D.Section.Polygon
