import Flows.Billiards3D.Rectangles.SmallBorel
import Flows.Billiards3D.Rectangles.SmallUniform
import Flows.Billiards3D.Rectangles.SmallJoinBound
import Flows.Billiards3D.Geometry.SlopeTable
import Flows.Billiards3D.Rectangles.DensSix
import Flows.Billiards3D.Visits.VisitFrequency

/-! # SmallSeven -/

open Billiard3D Real Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {β a K D e C lam : ℝ}

open Curvature Motion

/-- The common contraction bound may be increased
to the bound required by the section chart. -/
theorem Block.Q2.enlarge (h : A.Q2 lam C) (hc : C ≤ K) : A.Q2 lam K := by
  have he (n : ℕ) : C*exp (-lam*n) ≤ K*exp (-lam*n) :=
    mul_le_mul_of_nonneg_right hc (exp_pos _).le
  constructor
  · intro x y v
    exact ⟨(h.1 x y v).1,fun n => ((h.1 x y v).2 n).trans
      (mul_le_mul_of_nonneg_right (he n) dist_nonneg)⟩
  intro y x v
  exact ⟨(h.2 y x v).1,fun n => ((h.2 y x v).2 n).trans
    (mul_le_mul_of_nonneg_right (he n) dist_nonneg)⟩

set_option maxHeartbeats 900000 in
/-- Seven clauses of Proposition 18.1 on the same blocks
for the periodic model. The chart, both small scale exponents
and the contraction estimates are uniform in the return spacing. -/
theorem seven_in (hT : T.FiniteHorizon) :
    ∃ C lam β γ K κ a₀ c₅ c : ℝ, PairRates T C lam ∧ 0 < β ∧ β < lam/2 ∧
      0 < γ ∧ 1 ≤ K ∧ 0 < κ ∧ 0 < a₀ ∧ 0 < c₅ ∧ 0 < c ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ z : Orbit T, z.Good β n₀ ∧
        ∃ (W : Window.Data T) (hl : 3*(1+offset T) ≤ K),
        W.center = z.atSection 0 ∧ W.F = Window.frames z ∧
        ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ d : Coded (periodic hT) z β n₀ N C lam,
          ∃ D : ℝ, 1 ≤ D ∧ ∃ G : d.block.I × d.block.J → ℝ,
            d.block.Q1 G D ∧ d.block.Q2 γ K ∧ d.block.Spaced k ∧ d.block.Q5 γ c₅ D ∧
            d.block.Q6 G γ D ∧ d.block.Q7In G κ a₀ (W.chart (periodic hT) hl) 2 ∧ d.block.Q8 (Motion.flow hT) c D := by
  obtain ⟨C,lam,hp,b,hb,hf⟩ := six hT
  obtain ⟨b',hb',hj⟩ := join_table hT (periodic hT)
  obtain ⟨σ,hσ,hs⟩ := slope_table hT
  have hl := hp.positive
  let β := min (min b b') (min σ (lam/3))
  have hβ : 0 < β := lt_min (lt_min hb hb') (lt_min hσ (by positivity))
  have hβ' : β ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have hβ'' : β ≤ b' := (min_le_left _ _).trans (min_le_right _ _)
  have hβσ : β ≤ σ := (min_le_right _ _).trans (min_le_left _ _)
  have hβl : β < lam/2 := lt_of_le_of_lt ((min_le_right _ _).trans
    (min_le_right _ _ : min σ (lam/3) ≤ lam/3)) (by linarith only [hl])
  obtain ⟨c₅,γ,K₁,c,A₁,h₅,hγ,hK₁,hc,hA,n₀,hn,z,hz,hz'⟩ := hf β hβ hβ'
  obtain ⟨D,hD,hj'⟩ := hj β hβ hβ'' n₀
  let a := exp (-β*(n₀+1))
  have ha : 0 < a := exp_pos _
  obtain ⟨L,hL⟩ := hp.alignment ha
  obtain ⟨B,hB,hB'⟩ := hs a ha
  obtain ⟨P,hP,hq⟩ := projected_lower (M := Phase T) hT
  obtain ⟨W,hw,hw'⟩ := Window.exists_window z hT
  obtain ⟨d⟩ := Control.exists_of_incidence hT (Orbit.incidence hT)
  obtain ⟨K₀,hK₀,h⟩ := Block.uniform_q7_in d hw' hP hD ha
    (fun w u => hq (periodic hT) w u 0) (velocity_lower hT (periodic hT))
    (hB' β hβσ) hσ hB.le (hL β (by linarith only [hβl,hl])) hA
  let K := max K₁ (max K₀ (3*(1+offset T)))
  have hk : K₁ ≤ K := le_max_left _ _
  have hk' : K₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk'' : 3*(1+offset T) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let κ := min 1 (min (σ*c₅/4) (γ*c₅/4))
  let a₀ := min (γ/4) (γ*c₅/4)
  have hu : 0 < κ := by unfold κ; positivity
  have hw₀ : 0 < a₀ := by unfold a₀; positivity
  have hκ : κ < σ*c₅/2 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _ : min (σ*c₅/4) (γ*c₅/4) ≤ _))
      (by nlinarith only [mul_pos hσ h₅])
  have hκ' : κ < γ*c₅/2 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _ : min (σ*c₅/4) (γ*c₅/4) ≤ _))
      (by nlinarith only [mul_pos hγ h₅])
  have hu₀ : a₀ < γ/2 := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hγ])
  have hv₀ : a₀ < γ*c₅/2 := lt_of_le_of_lt (min_le_right _ _) (by nlinarith only [mul_pos hγ h₅])
  refine ⟨C,lam,β,γ,K,κ,a₀,c₅,c,hp,hβ,hβl,hγ,hK₁.trans hk,hu,hw₀,h₅,hc,
    n₀,hn,z,hz,W,hk'',hw,hw',fun k => ?_⟩
  filter_upwards [hz' k,hj',W.eventually_inside (β := β) (n₀ := n₀) hw (periodic hT) hp hk''] with N hN hJ hW
  obtain ⟨p,Z,hZ,G,h₁,h₁',h₂,h₃,hq₅,h₆,h₈⟩ := hN
  obtain ⟨_,h₇⟩ := h K hk' hγ h₅ hZ ⟨hu,min_le_left _ _⟩ hκ hκ' hu₀ hv₀
      (hW p) p.slow_on_block (hJ z p G h₁) h₁ hq₅ h₆
  exact ⟨p,Z,hZ,G,h₁',h₂.enlarge hk,h₃,hq₅,h₆,h₇,h₈⟩

/-- Seven clauses of Proposition 18.1 on the same blocks
for the periodic model. The chart, both small scale exponents
and the contraction estimates are uniform in the return spacing. -/
theorem seven (hT : T.FiniteHorizon) :
    ∃ C lam β γ K κ a₀ c₅ c : ℝ, PairRates T C lam ∧ 0 < β ∧ β < lam/2 ∧
      0 < γ ∧ 1 ≤ K ∧ 0 < κ ∧ 0 < a₀ ∧ 0 < c₅ ∧ 0 < c ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ z : Orbit T, z.Good β n₀ ∧
        ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ d : Coded (periodic hT) z β n₀ N C lam,
          ∃ D : ℝ, 1 ≤ D ∧ ∃ G : d.block.I × d.block.J → ℝ,
            d.block.Q1 G D ∧ d.block.Q2 γ K ∧ d.block.Spaced k ∧ d.block.Q5 γ c₅ D ∧
            d.block.Q6 G γ D ∧ d.block.Q7 G κ a₀ K 2 ∧ d.block.Q8 (Motion.flow hT) c D := by
  obtain ⟨C,lam,β,γ,K,κ,a₀,c₅,c,hp,hβ,hβl,hγ,hK,hu,hw₀,h₅,hc,
    n₀,hn,z,hz,W,hl,_,_,h⟩ := seven_in hT
  refine ⟨C,lam,β,γ,K,κ,a₀,c₅,c,hp,hβ,hβl,hγ,hK,hu,hw₀,h₅,hc,
    n₀,hn,z,hz,fun k => ?_⟩
  filter_upwards [h k] with N hN
  obtain ⟨p,Z,hZ,G,h₁,h₂,h₃,hq₅,h₆,h₇,h₈⟩ := hN
  exact ⟨p,Z,hZ,G,h₁,h₂,h₃,hq₅,h₆,h₇.forget,h₈⟩

/-- Qualitative collision mixing supplies the last
clause of Proposition 18.1 for the same periodic section. -/
theorem rectangles_of_mixing (hT : T.FiniteHorizon) (hm : T.Mixing) :
    Rectangles (periodic hT) (Motion.flow hT) := by
  obtain ⟨C,lam,β,γ,K,κ,a₀,c₅,c,_,hβ,hβ',hγ,hK,hκ,ha,h₅,hc,n₀,_,z,_,hz⟩ := seven hT
  refine ⟨offset_pos hT,flat_one hT _,γ,K,κ,a₀,2,hγ,hK,hκ,ha,by norm_num,fun k => ?_⟩
  obtain ⟨N,p,D,hD,G,h₁,h₂,h₃,hq₅,h₆,h₇,h₈⟩ := (hz k).exists
  obtain ⟨a,r,L,ha',hr,hL,h₄⟩ := p.q4 hm hβ hβ'
  exact ⟨p.block,G,r,a,c₅,c,max D L,hr,ha',h₅,hc,hD.trans (le_max_left _ _),
    p.enlarge hD h₁ (le_max_left _ _),h₂,h₃,h₄.enlarge (le_max_right _ _),
    hq₅.adjust hD (le_max_left _ _) le_rfl,h₆.enlarge (le_max_left _ _),h₇,
    h₈.enlarge hD hc (le_max_left _ _)⟩

end Flows.Billiards3D.Section
