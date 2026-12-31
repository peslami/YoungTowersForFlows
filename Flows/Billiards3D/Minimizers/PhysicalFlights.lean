import Flows.Billiards3D.Minimizers.UniformConstants
import Flows.Billiards3D.Geometry.Incidence

/-! # Physicality of finite joins without a common itinerary

The two reference halves agree only on the lifted ball at index zero.
The threshold on the chart scale is common to every finite depth.
-/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {x : Positions} {l r i : ℤ} {n : ℕ}

/-- Each flight keeps a fixed fraction of every squared test. At the junction
the incidence is estimated from the past leg, costing at most one scale step. -/
structure Physical (n : ℕ) (w u : Orbit T) (x : Positions) (α k : ℝ) : Prop where
  turns : Turns n w u x
  past : ∀ i ∈ Ico (-(n:ℤ)) 0, SafeLeg w x i (k*scale α i / (4*exp α))
  future : ∀ i ∈ Ico 0 (n:ℤ), SafeLeg u x i (k*scale α i / (4*exp α))

theorem complete_join {α k : ℝ} (hα : 0 < α) (hk : 0 < k)
    (h : Joined (some n) w u x)
    (hw : Guarded w (-n) 0 α k) (hu : Guarded u 0 n α k)
    (D : ℤ → ℝ)
    (hl : ∀ i ∈ Ico (-(n:ℤ)) 0, LegControl w x i (D i) (k*scale α i))
    (hr : ∀ i ∈ Ico 0 (n:ℤ), LegControl u x i (D i) (k*scale α i))
    (hz : ‖b w x 0‖ ≤ w.cosine 0 / 4) :
    Physical n w u x α k := by
  have ht : Turns n w u x := h.turns
    (fun j hj hj' => (hl j ⟨(hj.1 n rfl).1,hj'⟩).incidence)
    (fun j hj hj' => (hr j ⟨hj',by have := (hj.2 n rfl).2; omega⟩).incidence) hz
  have legOf {j : ℤ} (h₁ : -(n:ℤ) ≤ j) (h₂ : j < (n:ℤ)) : Leg (some n) j := by
    constructor <;> intro m hm <;> cases hm <;> omega
  have boost {m a : ℝ} (hp : 0 < m) (ha : m ≤ a) : m ≤ exp α * a :=
    ha.trans (le_mul_of_one_le_left (hp.le.trans ha) (one_le_exp_iff.mpr hα.le))
  refine ⟨ht,?_,?_⟩
  · intro j hj
    have hj₀ := hj.2
    have hj' := legOf hj.1 (by omega)
    have hp := mul_pos hk (scale_pos α j)
    apply safe_from_turns hα.le hp ht hj' w (hl j hj)
    · rw [sourceCos, ite_eq_left hj₀.le]
      exact boost hp (hw j hj).start
    rw [sourceCos, ite_eq_left (by omega : j+1 ≤ 0)]
    exact boost hp (hw j hj).finish
  intro j hj
  have hj₀ := hj.1
  have hj' := legOf (by omega) hj.2
  have hp := mul_pos hk (scale_pos α j)
  apply safe_from_turns hα.le hp ht hj' u (hr j hj)
  · rcases hj₀.eq_or_lt with h0|h0
    · subst j
      have hm : (-1:ℤ) ∈ Ico (-(n:ℤ)) 0 := by
        have := h.middle n rfl
        exact ⟨by omega,by decide⟩
      have ha := (hw (-1) hm).finish
      have hb := scale_prev hα.le (-1)
      norm_num only [neg_add_cancel] at ha hb
      have he : u.radius 0 = w.radius 0 := by rw [Orbit.radius,Orbit.radius,h.common]
      rw [sourceCos,ite_eq_left le_rfl,he]
      calc
        _ ≤ k * (exp α * scale α (-1)) := mul_le_mul_of_nonneg_left hb hk.le
        _ = exp α * (k * scale α (-1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ha (exp_pos _).le
    rw [sourceCos,ite_eq_right h0.not_ge]
    exact boost hp (hu j hj).start
  rw [sourceCos,ite_eq_right (by omega : ¬j+1 ≤ 0)]
  exact boost hp (hu j hj).finish

/-- Every joined polygon satisfies the same estimates, including the shortest
two-leg bridge. The displacement coefficient precedes the margin exponent. -/
theorem uniform_join (d : Control T) {e C₀ : ℝ} (he : 0 < e) (hc : 0 < C₀) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ α : ℝ, 0 < α → α ≤ speedRate d →
      ∃ K : ℝ, 1 ≤ K ∧ ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ (n : ℕ) (w u : Orbit T) (x : Positions),
      Joined (some n) w u x → e ≤ w.cosine 0 →
      ‖w.q 0 - u.q 0‖ ≤ C₀*h → ‖w.v 0 - u.v 0‖ ≤ C₀*h →
      Guarded w (-n) 0 α (K*h) → Guarded u 0 n α (K*h) →
      Physical n w u x α (K*h) ∧
      (∀ i ∈ Ico (-(n:ℤ)) 0,
        LegControl w x i (Q*h*scale (speedRate d) i) (K*h*scale α i)) ∧
      (∀ i ∈ Ico 0 (n:ℤ),
        LegControl u x i (Q*h*scale (speedRate d) i) (K*h*scale α i)) := by
  obtain ⟨B,hB,hj⟩ := joined_estimates d he
  obtain ⟨Q,hQ,hg⟩ := guarded_window d he (mul_pos (zero_lt_one.trans_le hB) hc)
  refine ⟨Q,hQ,fun α hα hs => ?_⟩
  obtain ⟨K,hK,h₀,hp,hg'⟩ := hg α hα hs
  refine ⟨K,hK,h₀,hp,fun h hh hh' n w u x hx hw hq hv gl gr => ?_⟩
  obtain ⟨ha,hb,hd⟩ := hj n w u x _ hx hw hq hv
  rw [← mul_assoc B C₀ h] at ha hb hd
  obtain ⟨hz,hg''⟩ := hg' h hh hh'
  have hl := hg'' w x _ _ hb gl
  have hr := hg'' u x _ _ hd gr
  have hs₀ := ha.2.trans (hz.trans (by linarith only [hw] : e/4 ≤ w.cosine 0/4))
  exact ⟨complete_join hα (mul_pos (zero_lt_one.trans_le hK) hh) hx gl gr
    (fun i => Q*h*scale (speedRate d) i) hl hr hs₀,hl,hr⟩

end Flows.Billiards3D.Section.Polygon
end
