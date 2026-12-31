import Flows.Billiards3D.Rectangles.DensTransfer
import Flows.Billiards3D.Exchange.SwapTable
import Flows.Billiards3D.Visits.VisitCommonTests

/-! # DensSix -/

open Billiard3D Real Set Filter
noncomputable section
namespace Flows.Billiards3D.Section
open Motion

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {C D γ : ℝ}

/-- Increase the common prefactor on all three
estimates while keeping the representative. -/
theorem Block.Q6.enlarge (h : A.Q6 H γ C) (hd : C ≤ D) : A.Q6 H γ D := by
  intro x u n hk y v
  obtain ⟨h₁,h₂,h₃⟩ := h x u n hk y v
  have he := mul_le_mul_of_nonneg_right hd (exp_pos (-γ*n)).le
  exact ⟨h₁.trans he,h₂.trans he,h₃.trans he⟩

/-- The same coded blocks have Q1, Q2, Q3,
Q5, Q6 and Q8. In addition to their common prefactor retain
the original density bound uniform in the return spacing. -/
theorem six (hT : T.FiniteHorizon) :
    ∃ C lam : ℝ, PairRates T C lam ∧ ∃ b : ℝ, 0 < b ∧
      ∀ β : ℝ, 0 < β → β ≤ b →
      ∃ c₅ γ K c A : ℝ, 0 < c₅ ∧ 0 < γ ∧ 1 ≤ K ∧ 0 < c ∧ 1 ≤ A ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ z : Orbit T, z.Good β n₀ ∧
        ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ d : Coded (periodic hT) z β n₀ N C lam,
          ∃ D : ℝ, 1 ≤ D ∧ ∃ G : d.block.I × d.block.J → ℝ,
            d.block.Q1 G A ∧ d.block.Q1 G D ∧ d.block.Q2 γ K ∧ d.block.Spaced k ∧
            d.block.Q5 γ c₅ D ∧ d.block.Q6 G γ D ∧ d.block.Q8 (Motion.flow hT) c D := by
  obtain ⟨C,lam,hp,h⟩ := late_blocks hT
  obtain ⟨b,hb,hf⟩ := exchange_of_rates hT (periodic hT) hp
  have hL := hp.positive
  refine ⟨C,lam,hp,min b (lam/3),lt_min hb (by positivity),fun β hβ h' => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h'
  obtain ⟨a,g,K,c,ha,hg,hK,hc,n₀,hn,z,hz,hz'⟩ := h β hβ (by linarith only [h₂,hL])
  obtain ⟨N₀,B,δ,hB,hδ,he⟩ := hf β hβ h₁ n₀
  let γ := min g (min (lam/3) δ)
  have hu : 0 < γ := lt_min hg (lt_min (by positivity) hδ)
  have h₃ : γ ≤ g := min_le_left _ _
  obtain ⟨h₄,h₅⟩ := le_min_iff.mp (min_le_right g (min (lam/3) δ))
  have hA : 1 ≤ 1+B := le_add_of_nonneg_right hB.le

  refine ⟨a,γ,K,c,1+B,ha,hu,hK,hc,hA,n₀,hn,z,hz,fun k => ?_⟩
  filter_upwards [hz' k,eventually_ge_atTop N₀] with N hN hN'
  obtain ⟨d,L,hL',hq₂,hq₃,hq₅,hq₈⟩ := hN
  have hx := he N hN' z d
  obtain ⟨D,hD,G,h₀,hG,h₆⟩ :=
    d.from_exchange_preserve hA hB.le hu h₄ h₅ hx.upper hx.forward
  exact ⟨d,max L D,hL'.trans (le_max_left _ _),G,h₀,d.enlarge hD hG (le_max_right _ _),
    hq₂.reduce hK h₃,hq₃,hq₅.adjust hL' (le_max_left _ _) h₃,h₆.enlarge (le_max_right _ _),
    hq₈.enlarge hL' hc (le_max_left _ _)⟩

end Flows.Billiards3D.Section
