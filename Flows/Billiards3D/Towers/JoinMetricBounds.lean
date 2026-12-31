import Flows.Billiards3D.Towers.JoinFutureMetric
import Flows.Billiards3D.Towers.JoinPastIntegral

/-! # Density normalization and comparison of aligned readings -/

open Set Real Billiard3D MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit Motion

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam γ K L δ : ℝ} {n₀ N : ℕ}
    (d : Coded S z β n₀ N C lam)

/-- Integrate in the second past coordinate.
For fixed futures x,u and past y, the normalization in Q1 replaces each
integral of the density over pasts by one. -/
theorem density_lip (hγ : 0 < γ) {H : d.block.I × d.block.J → ℝ}
    (h₁ : d.block.Q1 H L) (hL : 0 < L) (h₆ : d.block.Q6 H γ K) (hK : 0 ≤ K) :
    letI := d.futureMetric hγ
    ∀ x u y, |H (x,y)-H (u,y)| ≤ (K*L)*dist x u := by
  let := d.futureMetric hγ
  obtain ⟨_,_,_,_,_,hb,_,hm,_⟩ := h₁
  have hp (p) : 0 < H p := (inv_pos.mpr hL).trans_le (hb p).1
  have hi (x) : Integrable (fun v => H (x,v)) d.block.second := by
    by_contra h
    exact one_ne_zero ((hm x).symm.trans (integral_undef h))
  have hh (x u : d.block.I) (y : d.block.J) : H (x,y)-H (u,y) ≤ (K*L)*dist x u := by
    have h := integral_mono ((hi u).const_mul (H (x,y)))
      ((hi x).const_mul ((1+K*dist x u)*H (u,y))) (fun v => by
        change H (x,y)*H (u,v) ≤ (1+K*dist x u)*H (u,y)*H (x,v)
        have hr := (abs_le.mp (d.metric_q6 hγ h₆ hp x u y v).2.2).2
        have ht := (div_le_iff₀ (mul_pos (hp (x,v)) (hp (u,y)))).mp
          (sub_le_iff_le_add.mp hr)
        exact ht.trans_eq (by ring))
    rw [integral_const_mul,integral_const_mul,hm,hm,mul_one,mul_one] at h
    linarith only [h,mul_le_mul_of_nonneg_left (hb (u,y)).2
      (mul_nonneg hK (dist_nonneg (x := x) (y := u)))]
  intro x u y
  have ht := hh u x y
  rw [dist_comm u x] at ht
  exact abs_le.mpr ⟨by linarith only [ht],hh x u y⟩

variable {hT : T.FiniteHorizon} (p : Coded (periodic hT) z β n₀ N C lam)

/-- Past flights from aligned origins. -/
theorem aligned (hγ : 0 < γ) {H : p.block.I × p.block.J → ℝ}
    (D : Control T) (h₂ : p.block.Q2 δ L) (hδ : 0 < δ) (hL : 1 ≤ L)
    (h₆ : p.block.Q6 H γ K) {a b t : ℝ} (x x' : p.block.I) (y : p.block.J)
    (ha : a ≤ -offset T) (hb : b-a = p.block.b y x x') (ht : 1 ≤ t)
    (g : Phase T → ℝ) (hg : Framework.HolderControl g 1 1) :
    letI := p.futureMetric hγ
    (∫ s in (0:ℝ)..1, |g (evolve hT (s-t+a) (p.block.point (x,y))) -
      g (evolve hT (s-t+b) (p.block.point (x',y)))|^2) ≤
      (2*(1+D.L+offset T) + 8*(1-exp (-δ))⁻¹)*L*K*dist x x' := by
  let := p.futureMetric hγ
  have h : dist (p.block.point (x,y)) (p.block.point (x',y)) ≤ K*dist x x' := by
    by_cases he : x = x'
    · subst x'; simp
    obtain ⟨n,hn,hq⟩ := p.distance_depth hγ x x' he y
    rw [hn]
    exact (h₆ x x' n ⟨y,(hq y n).mpr le_rfl⟩ y y).1
  refine (Block.aligned_section D h₂ hδ hL x x' y ha hb ht g hg).trans ?_
  rw [mul_assoc _ K]
  have ho := offset_pos hT
  have hu := D.upper_pos
  have h₀ := zero_lt_one.trans_le hL
  have hr := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Flows.Billiards3D.Section.Coded
