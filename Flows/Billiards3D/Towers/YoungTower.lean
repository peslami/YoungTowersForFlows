import Flows.Billiards3D.Towers.YoungPhase

/-! # The billiard Young structure with its Liouville measure -/

open Billiard3D MeasureTheory Set Real Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {A : Block (periodic hT)}
    [MetricSpace A.I] {γ K δ : ℝ} {k : ℕ} {ι : Type}
open Tower Filter
namespace Coded
variable {z : Orbit T} {β C lam L a b c : ℝ} {n₀ N : ℕ}
    (p : Coded (periodic hT) z β n₀ N C lam)

/-- Young structures of the supported block.
One family of branches works for every sufficiently long iterate.
The alphabet consists of positive first-return words. -/
def Carries (hγ : 0 < γ) (H : p.block.I × p.block.J → ℝ) (k : ℕ) : Prop :=
  letI := p.futureMetric hγ
  letI := p.pastMetric hγ
  Nonempty p.block.first.support ∧ Nonempty p.block.J ∧
  ∃ U : ℝ, (∀ y u x, offset T + 1 + |p.block.b y u x| < U) ∧
    ∀ (u : p.block.first.support) (v : p.block.J),
      letI : MeasurableSpace (p.Positive (periodicSteps hT) v) := ⊤
      ∃ P : Branches p.block (periodicSteps hT) (p.Positive (periodicSteps hT) v) γ k,
      ∀ᶠ m : ℕ in atTop,
        ∃ Y : YoungStructure (flow hT) p.block.first.support p.block.J
            (Fin m → p.Positive (periodicSteps hT) v),
          Y.ExponentialTail ∧ Y.B = (P.data u.val v U).block P.F m ∧
          Y.b = p.block.base v ∧ Y.u = p.block.source u.val U ∧
          Y.F = P.F^[m] ∧ Y.A = blockStrip P.F P.strip m ∧
          Y.ν = Support.core p.block.first ∧ Y.ζ = 1 ∧
          Y.q = blockWeight (P.data u.val v U)
            (RectangleLaw.weight (P.data u.val v U) p.block.second (H ∘ p.block.includePair)) m ∧
          ∀ V : Y.Realization, MeasurePreserving (fun q => (q.1,V.π q.2)) V.E.m
            (p.block.retained H) ∧ V.phaseMeasure = vol hT

set_option maxHeartbeats 1000000 in
/-- Proposition 21.3 (The billiard tower).
Only the visit estimate uses qualitative mixing in the construction
of the required rectangle. The two clocks before grouping may be signed. -/
theorem tower (hγ : 0 < γ) {H : p.block.I × p.block.J → ℝ}
    (h₁ : p.block.Q1 H K) (hK : 1 ≤ K) (h₂ : p.block.Q2 γ L) (hL : 1 ≤ L)
    (h₃ : p.block.Spaced k) (h₄ : p.block.Q4 a b K) (ha : 0 < a) (hb : 0 < b)
    (h₆ : p.block.Q6 H γ K) (h₈ : p.block.Q8 (flow hT) c K) (hc : 0 < c) :
    p.Carries hγ H k := by
  let := p.futureMetric hγ
  let := p.pastMetric hγ
  have := p.future_borel hγ
  have := p.future_compact hγ
  have : NeZero p.block.first := ⟨fun h => by
    have e := h₁.2.2.1
    rw [h,FunLike.coe_zero,Pi.zero_apply] at e
    exact zero_ne_one e⟩
  obtain ⟨x,hx⟩ := (show ∀ᵐ x ∂p.block.first, x ∈ p.block.first.support from
    Measure.support_mem_ae).exists
  obtain ⟨y,_⟩ := nonempty_of_measure_ne_zero (h₁.2.2.2.1.trans_ne one_ne_zero)
  obtain ⟨D⟩ := Control.exists_of_incidence hT (Orbit.incidence hT)
  let U := offset T + 2 + L*((1+offset T)*(2*C))
  have hu (y u x) : offset T + 1 + |p.block.b y u x| < U := by
    unfold U
    linarith only [(Block.shifts_uniform hT p.rates p.block h₁ h₂ hL).2 y u x]
  have hU (y u x) : offset T + p.block.b y u x ≤ U := by
    linarith only [hu y u x,le_abs_self (p.block.b y u x)]
  refine ⟨⟨⟨x,hx⟩⟩,⟨y⟩,U,hu,fun u v => ?_⟩
  let ι := p.Positive (periodicSteps hT) v
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  obtain ⟨P⟩ := p.branches (periodicSteps hT) hγ h₁ (zero_lt_one.trans_le hK) h₃ v
  refine ⟨P,?_⟩
  filter_upwards [p.grouped hγ D h₁ hK h₂ hL h₃ h₄ ha hb h₆ h₈ hc hU u v ι P] with m hm
  exact P.volume D h₁ h₂ h₃ h₄ ha hb h₈ hm

end Coded

/-- For Proposition 21.3. Tower and rectangle estimates on the same block.
The chart and exponents are uniform in the prescribed return spacing.
The qualitative mixing assumption is used only in obtaining Q4. -/
theorem towers_of_mixing (hT : T.FiniteHorizon) (hm : T.Mixing) :
    ∃ C lam β γ K κ a₀ c₅ c : ℝ, PairRates T C lam ∧ 0 < β ∧ β < lam/2 ∧
      ∃ hγ : 0 < γ, 1 ≤ K ∧ 0 < κ ∧ 0 < a₀ ∧ 0 < c₅ ∧ 0 < c ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ z : Orbit T, z.Good β n₀ ∧
        ∃ (W : Window.Data T) (hl : 3*(1+offset T) ≤ K),
        W.center = z.atSection 0 ∧ W.F = Window.frames z ∧
        ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ d : Coded (periodic hT) z β n₀ N C lam,
          ∃ D a r : ℝ, 1 ≤ D ∧ 0 < a ∧ 0 < r ∧ ∃ G : d.block.I × d.block.J → ℝ,
            d.block.Q1 G D ∧ d.block.Q2 γ K ∧ d.block.Spaced k ∧
            d.block.Q4 a r D ∧ d.block.Q5 γ c₅ D ∧ d.block.Q6 G γ D ∧
            d.block.Q7In G κ a₀ (W.chart (periodic hT) hl) 2 ∧
            d.block.Q8 (flow hT) c D ∧ d.Carries hγ G k := by
  obtain ⟨C,lam,β,γ,K,κ,a₀,c₅,c,hp,hβ,hβ',hγ,hK,hκ,ha,h₅,hc,
    n₀,hn,z,hz,W,hl,hw,hf,h⟩ := seven_in hT
  refine ⟨C,lam,β,γ,K,κ,a₀,c₅,c,hp,hβ,hβ',hγ,hK,hκ,ha,h₅,hc,
    n₀,hn,z,hz,W,hl,hw,hf,fun k => ?_⟩
  filter_upwards [h k] with N hN
  obtain ⟨d,D,hD,G,h₁,h₂,h₃,hq₅,h₆,h₇,h₈⟩ := hN
  obtain ⟨a,r,L,ha',hr,_,h₄⟩ := d.q4 hm hβ hβ'
  have h₁' := d.enlarge hD h₁ (le_max_left D L)
  have h₄' := h₄.enlarge (le_max_right D L)
  have h₆' := h₆.enlarge (le_max_left D L)
  have h₈' := h₈.enlarge hD hc (le_max_left D L)
  have hd := hD.trans (le_max_left D L)
  exact ⟨d,max D L,a,r,hd,ha',hr,G,h₁',h₂,h₃,h₄',
    hq₅.adjust hD (le_max_left _ _) le_rfl,h₆',h₇,h₈',
    d.tower hγ h₁' hd h₂ hK h₃ h₄' ha' hr h₆' h₈' hc⟩

end Flows.Billiards3D.Section
