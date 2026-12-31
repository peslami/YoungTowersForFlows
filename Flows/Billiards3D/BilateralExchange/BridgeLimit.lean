import Flows.Billiards3D.BilateralExchange.LegLimit
import Flows.Billiards3D.BilateralExchange.HalfOrbitAgreement
import Flows.Billiards3D.BilateralExchange.AllDepths
/-! # Compactness and uniqueness on the whole spliced word -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

variable {a : ℕ → Positions} {N : ℕ → ℕ}

theorem states_limit {x : Positions} (hj : Joined none w u x)
    (hn : Tendsto N atTop atTop) (ha : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun j => states T (some (N j)) (a j)) atTop (𝓝 (states T none x)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  rw [states_eq T x (show Leg none i by simp [Leg,Inside])]
  refine ((tendsto_pi_nhds.mp ha i).prodMk_nhds (velocity_tendsto ha (hj.positive i))).congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop (i.natAbs+1))] with j h
  exact (states_eq T (a j) (show Leg (some (N j)) i by
    constructor <;> intro m hm <;> cases hm <;> omega)).symm

/-- Compactness in the countable product gives a single subsequence for all
indices. Uniqueness on the common lifted word removes the extraction. -/
theorem bridge_limit (hT : T.FiniteHorizon) (d : Control T) (hk : 0 < k)
    (hn : Tendsto N atTop atTop)
    (hj : ∀ j, Joined (some (N j)) w u (a j))
    (hp : ∀ j, Physical (N j) w u (a j) α k) :
    ∃ v : Orbit T, Crossed none w u v.col ∧ v.ball = splice w u ∧
      Tendsto (fun j => states T (some (N j)) (a j)) atTop (𝓝 v.col) := by
  obtain ⟨x,_,φ,hφ,ha⟩ := (compact_sites T _).tendsto_subseq (fun j => (hj j).near)
  obtain ⟨_,hx⟩ := physical_limit d hk (hn.comp hφ.tendsto_atTop) ha
    (fun j => hj (φ j)) (fun j => hp (φ j))
  obtain ⟨v,hv⟩ := hx.toSegment.bilateral
  rw [← hv] at hx
  refine ⟨v,hx,hx.toSegment.word,?_⟩
  intro U hU
  change ∀ᶠ j in atTop, states T (some (N j)) (a j) ∈ U
  by_contra h
  obtain ⟨ψ,hψ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨y,_,σ,hσ,hy⟩ := (compact_sites T _).tendsto_subseq (fun j => (hj (ψ j)).near)
  have ht := hn.comp (hψ.tendsto_atTop.comp hσ.tendsto_atTop)
  obtain ⟨hj',hc⟩ := physical_limit d hk ht hy
    (fun j => hj (ψ (σ j))) (fun j => hp (ψ (σ j)))
  have hlim := states_limit hj' ht hy
  rw [hc.toSegment.unique_all hx.toSegment hT] at hlim
  obtain ⟨j,hj''⟩ := (hlim.eventually (show ∀ᶠ z in 𝓝 v.col, z ∈ U from hU)).exists
  exact hbad (σ j) hj''

end Flows.Billiards3D.Section.Polygon
end
