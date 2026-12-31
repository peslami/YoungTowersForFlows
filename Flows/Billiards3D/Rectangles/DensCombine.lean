import Flows.Billiards3D.Rectangles.DensNormalizedQ6

/-! # DensCombine -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam : ℝ} {n₀ N n : ℕ}
    (d : Coded S z β n₀ N C lam)

/-- Replace the density bound by a larger common
prefactor while preserving the same marginals. -/
theorem enlarge {A B : ℝ} {H : d.block.I × d.block.J → ℝ} (hA : 1 ≤ A)
    (h : d.block.Q1 H A) (hle : A ≤ B) : d.block.Q1 H B := by
  obtain ⟨ha,hb,hf,hs,hm,hc,hd,hx,hy⟩ := h
  refine ⟨ha,hb,hf,hs,hm,fun p => ?_,hd,hx,hy⟩
  have hi : B⁻¹ ≤ A⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (zero_lt_one.trans_le hA) hle
  exact ⟨hi.trans (hc p).1,(hc p).2.trans hle⟩

/-- Reduce the rate and enlarge the prefactor at
nonnegative depths. -/
theorem reduce {A B γ δ : ℝ} (hB : 1 ≤ B) (h : A ≤ B) (hg : γ ≤ δ) (n : ℕ) :
    A * exp (-δ*n) ≤ B * exp (-γ*n) :=
  mul_le_mul h (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hg)
    (by positivity))) (exp_pos _).le (zero_le_one.trans hB)

/-- For any common rate below the two indicated
rates, the geometric estimates and the exchange bound yield Q1
and Q6 on the same block and with the same density. -/
theorem all_q6_preserve {A B γ δ : ℝ} {H : d.block.I × d.block.J → ℝ}
    (hA : 1 ≤ A) (h₁ : d.block.Q1 H A) (hB : 0 ≤ B)
    (hg : 0 < γ) (hl : γ ≤ lam/3) (hd : γ ≤ δ)
    (he : ∀ n : ℕ, ∀ᵐ x ∂d.block.first, ∀ᵐ u ∂d.block.first, ∀ᵐ y ∂d.block.second,
      ∀ᵐ v ∂d.block.second, Agree (d.block.orbitAt (x,y)) (d.block.orbitAt (u,v))
        (Icc 0 (n:ℤ)) → |H (x,y)*H (u,v)/(H (x,v)*H (u,y))-1| ≤ B * exp (-δ*n)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ G : d.block.I × d.block.J → ℝ,
      d.block.Q1 G A ∧ d.block.Q1 G D ∧ d.block.Q6 G γ D ∧ G =ᵐ[d.block.first.prod d.block.second] H := by
  have ht : Tendsto (fun n : ℕ => B * exp (-δ*n)) atTop (𝓝 0) := by
    have h := (tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (hg.trans_le hd))) : Tendsto (fun n : ℕ => exp (-δ*n)) atTop (𝓝 0))
    simpa using h.const_mul B
  obtain ⟨G,hG,hE,h₃⟩ := d.normalize_q6 hA h₁ (fun n => by positivity) ht he
  let D₁ := (1+offset T)*C
  let D₂ := 4*C*exp lam*(1-exp (-(lam/3)))⁻¹
  let D₃ := 4*A^5*B
  let D := max (max A D₁) (max D₂ D₃)
  have ha : A ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hD := hA.trans ha
  refine ⟨D,hD,G,hG,d.enlarge hA hG ha,?_,hE⟩
  intro x u n hk y v
  obtain ⟨hp,hq⟩ := d.future_bounds hk y v
  have hl' : γ ≤ lam := by linarith
  have h₄ := h₃ x u n hk y v
  rw [← mul_assoc] at h₄
  exact ⟨hp.trans (reduce hD ((le_max_right _ _).trans (le_max_left _ _)) hl' n),
    hq.trans (reduce hD ((le_max_left _ _).trans (le_max_right _ _)) hl n),
    h₄.trans (reduce hD ((le_max_right _ _).trans (le_max_right _ _)) hd n)⟩

/-- For any common rate below the two indicated
rates, the geometric estimates and the exchange bound yield Q1
and Q6 on the same block and with the same density. -/
theorem all_q6 {A B γ δ : ℝ} {H : d.block.I × d.block.J → ℝ}
    (hA : 1 ≤ A) (h₁ : d.block.Q1 H A) (hB : 0 ≤ B)
    (hg : 0 < γ) (hl : γ ≤ lam/3) (hd : γ ≤ δ)
    (he : ∀ n : ℕ, ∀ᵐ x ∂d.block.first, ∀ᵐ u ∂d.block.first, ∀ᵐ y ∂d.block.second,
      ∀ᵐ v ∂d.block.second, Agree (d.block.orbitAt (x,y)) (d.block.orbitAt (u,v))
        (Icc 0 (n:ℤ)) → |H (x,y)*H (u,v)/(H (x,v)*H (u,y))-1| ≤ B * exp (-δ*n)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ G : d.block.I × d.block.J → ℝ,
      d.block.Q1 G D ∧ d.block.Q6 G γ D ∧ G =ᵐ[d.block.first.prod d.block.second] H := by
  obtain ⟨D,hD,G,_,hG,h₆,heq⟩ := d.all_q6_preserve hA h₁ hB hg hl hd he
  exact ⟨D,hD,G,hG,h₆,heq⟩

end Flows.Billiards3D.Section.Coded
