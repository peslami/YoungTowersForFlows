import Flows.Billiards3D.Rectangles.SmallSeven

/-! # Simultaneous rectangle estimates for the periodic section -/

open Billiard3D Set Filter
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}

/-- A common membership and exceptional set constant.
The threshold for small side lengths can depend on the enlarged constant. -/
theorem Block.Q7.enlarge {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {κ a K C D : ℝ}
    (h : A.Q7 H κ a K C) (hD : C ≤ D) : A.Q7 H κ a K D := by
  obtain ⟨U,hU,h⟩ := h
  refine ⟨U,hU,fun b hb => ?_⟩
  obtain ⟨e₀,h₀,he⟩ := h b (hD.trans hb)
  refine ⟨e₀,h₀,fun e hp hs => ?_⟩
  obtain ⟨E,hE,hm,ht,hc⟩ := he e hp hs
  exact ⟨E,hE,hm.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hp.le a))),ht,hc⟩

open Motion

/-- Proposition 18.1 (Rectangles on the shifted section).
The chart bound and small scale exponents precede the return spacing.
All eight estimates hold on the same block with a common prefactor.
The qualitative collision mixing hypothesis is used for Q4. -/
theorem rectangles (hT : T.FiniteHorizon) (hm : T.Mixing) :
    ∃ γ K κ a₀ c₅ c : ℝ, 0 < γ ∧ 1 ≤ K ∧ 0 < κ ∧ 0 < a₀ ∧ 0 < c₅ ∧ 0 < c ∧
      ∀ k : ℕ, ∃ (A : Block (periodic hT)) (H : A.I × A.J → ℝ) (r a C : ℝ),
        0 < r ∧ 0 < a ∧ K ≤ C ∧
        A.Q1 H C ∧ A.Q2 γ C ∧ A.Spaced k ∧ A.Q4 a r C ∧
        A.Q5 γ c₅ C ∧ A.Q6 H γ C ∧ A.Q7 H κ a₀ K C ∧ A.Q8 (flow hT) c C := by
  obtain ⟨_,_,_,γ,K,κ,a₀,c₅,c,_,hβ,hβ',hγ,hK,hκ,ha,h₅,hc,_,_,_,_,hz⟩ := seven hT
  refine ⟨γ,K,κ,a₀,c₅,c,hγ,hK,hκ,ha,h₅,hc,fun k => ?_⟩
  obtain ⟨_,p,D,hD,G,h₁,h₂,h₃,hq₅,h₆,h₇,h₈⟩ := (hz k).exists
  obtain ⟨a,r,L,ha',hr,_,h₄⟩ := p.q4 hm hβ hβ'
  let C := max (max K 2) (max D L)
  have hK' : K ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have ht : 2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hd : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hl : L ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨p.block,G,r,a,C,hr,ha',hK',p.enlarge hD h₁ hd,h₂.enlarge hK',h₃,
    h₄.enlarge hl,hq₅.adjust hD hd le_rfl,h₆.enlarge hd,h₇.enlarge ht,h₈.enlarge hD hc hd⟩

end Flows.Billiards3D.Section
