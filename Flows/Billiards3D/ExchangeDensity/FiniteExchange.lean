import Flows.Billiards3D.ExchangeDensity.GuardEvent
import Flows.Billiards3D.ExchangeDensity.MeasureMap
import Flows.Billiards3D.ExchangeDensity.ExchangeBound

/-! # Uniform finite exchange on the admissible section pairs -/
open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {x : Positions} {i : ℤ} {n : ℕ} {α k : ℝ}

variable {o : Label T} {e t : ℝ}
local notation "X" => E3 × E3

def readAt (o : Label T) := unroll (fun _ => o)

theorem readAt_mid (hw : w.ball 0 = o) : readAt o (midState w) = w.col 0 := by
  have he : midState w = periodic (fun _ => o) (w.col 0) := by
    rw [midState,periodic,hw]
    rfl
  rw [readAt,he,unroll_periodic]

/-- Both central states are read in the same lift. -/
def pairDomain (o : Label T) (n : ℕ) (e t α k : ℝ) : Set (X × X) :=
  (guardEvent o n e α k ×ˢ guardEvent o n e α k) ∩
    ({p | ‖(readAt o p.1).1 - (readAt o p.2).1‖ ≤ t} ∩
     {p | ‖(readAt o p.1).2 - (readAt o p.2).2‖ ≤ t})

theorem pairDomain_measurable (hT : T.FiniteHorizon) :
    MeasurableSet (pairDomain o n e t α k) := by
  have hg := guardEvent_measurable hT o n e α k
  have hu : Continuous (readAt o) := by unfold readAt unroll tshift flow0; fun_prop
  exact (hg.prod hg).inter ((measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const))

theorem mem_pairDomain (hw : w.ball 0 = o) (hu : u.ball 0 = o) :
    (midState w,midState u) ∈ pairDomain o n e t α k ↔ PairGuards n w u e t α k := by
  simp only [pairDomain,mem_inter_iff,mem_prod,mem_ofPred_eq,mem_guardEvent hw,
    mem_guardEvent hu,readAt_mid hw,readAt_mid hu]
  constructor
  · rintro ⟨⟨⟨a,b,c⟩,⟨d,f,g⟩⟩,i,j⟩
    exact ⟨hw.trans hu.symm,a,d,i,j,b,c,f,g⟩
  · intro g
    exact ⟨⟨⟨g.first,g.past,g.future⟩,g.second,g.otherPast,g.otherFuture⟩,g.position,g.direction⟩

/-- The same constant controls both pointwise comparison and the pushforward
of the restricted product measure for every positive depth and central lift. -/
theorem uniform_finite_exchange (hT : T.FiniteHorizon) {C₀ : ℝ}
    (he : 0 < e) (hc : 0 < C₀) :
    ∃ s : ℝ, 0 < s ∧ ∀ α : ℝ, 0 < α → 7*α/4 < s →
    ∃ K : ℝ, 1 ≤ K ∧ ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ C : ℝ, 0 < C ∧ ExchangeEstimate T e (C₀*h) α (K*h) C ∧
      ∀ n : ℕ, 0 < n → ∀ o : Label T,
        MeasurableSet (pairDomain o n e (C₀*h) α (K*h)) ∧
        ∃ f, RealizesSwap o n f ∧
          Measure.map f (((T.muFlat (offset T)).prod (T.muFlat (offset T))).restrict
            (pairDomain o n e (C₀*h) α (K*h))) ≤
              ENNReal.ofReal C • ((T.muFlat (offset T)).prod (T.muFlat (offset T))) := by
  obtain ⟨s,hs,h⟩ := uniform_density hT he hc
  refine ⟨s,hs,fun α ha hs' => ?_⟩
  obtain ⟨K,hK,h₀,hp,hh⟩ := h α ha hs'
  refine ⟨K,hK,h₀,hp,fun r hr hr' => ?_⟩
  obtain ⟨C,hC,H⟩ := hh r hr hr'
  refine ⟨C,hC,H,fun n hn o => ⟨pairDomain_measurable hT,?_⟩⟩
  apply finite_map_domination hT hn (pairDomain_measurable hT)
    (Eventually.of_forall fun p hp => ⟨guardEvent_over hT hp.1.1,guardEvent_over hT hp.1.2⟩)
  intro w u hw hu hp'
  have g := (mem_pairDomain hw hu).mp hp'
  obtain ⟨hl,hright,_⟩ := H n hn w u g
  exact ⟨hl.exists_crossed,hright.exists_crossed,ExchangeEstimate.regular hT H hn g⟩

end Flows.Billiards3D.Section.Polygon
end
