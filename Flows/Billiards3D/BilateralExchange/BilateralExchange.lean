import Flows.Billiards3D.BilateralExchange.LimitMap

/-! # Limiting exchange with a depth-independent measure bound -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

/-- The finite and geometric thresholds are reconciled by strengthening
only the safety multiplier and shrinking the upper scale. No loss in the
finite coefficient occurs on the common domain. -/
theorem uniform_bilateral_exchange (hT : T.FiniteHorizon) {C₀ : ℝ}
    (he : 0 < e) (hc : 0 < C₀) :
    ∃ s H : ℝ, 0 < s ∧ 0 < H ∧ ∀ α : ℝ, 0 < α → 7*α/4 < s →
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 1 ≤ K ∧ ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ExchangeEstimate T e (C₀*h) α (K*h) C ∧
        ∀ o : Label T, ∃ F, LimitExchange o e (C₀*h) α (K*h) (H*h) B r C F := by
  classical
  obtain ⟨s₁,hs₁,hfin⟩ := uniform_finite_exchange hT he hc
  obtain ⟨s₂,H,hs₂,hH,hgeo⟩ := uniform_junctions hT he hc
  refine ⟨min s₁ s₂,H,lt_min hs₁ hs₂,hH,fun α ha hs => ?_⟩
  obtain ⟨hs',hs''⟩ := lt_min_iff.mp hs
  obtain ⟨K₁,hK₁,d₁,hd₁,hf⟩ := hfin α ha hs'
  obtain ⟨K₂,_,d₂,hd₂,hg⟩ := hgeo α ha hs''
  let K := max K₁ K₂
  refine ⟨s₂-α/4,by linarith only [ha,hs''],K,hK₁.trans (le_max_left _ _),
    min d₁ d₂,lt_min hd₁ hd₂,fun h hh hsmall => ?_⟩
  obtain ⟨C,hC,hd,hm⟩ := hf h hh (le_min_iff.mp hsmall).1
  obtain ⟨B,hB,hj⟩ := hg h hh (le_min_iff.mp hsmall).2
  have h₁ : K₁*h ≤ K*h := mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le
  have h₂ : K₂*h ≤ K*h := mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le
  have j : Junctions T e (C₀*h) α (K*h) (H*h) B (s₂-α/4) :=
    fun w u g => hj w u (fun n hn => guards_lower (g n hn) h₂)
  refine ⟨C,B,hC,hB,fun n hn w u g => hd n hn w u (guards_lower g h₁),fun o => ?_⟩
  have ex (n : ℕ) : ∃ f, 0 < n → RealizesSwap o n f ∧
      Measure.map f ((pairMeasure T).restrict (allDepths o e (C₀*h) α (K*h))) ≤
        ENNReal.ofReal C • pairMeasure T := by
    by_cases hn : 0 < n
    · obtain ⟨f,hr,hb⟩ := (hm n hn o).2
      exact ⟨f,fun _ => ⟨hr,(Measure.map_mono (Measure.restrict_mono
        (domain_subset hT h₁ hn) le_rfl) hr.measurable).trans hb⟩⟩
    exact ⟨id,fun hp => (hn hp).elim⟩
  choose f hf' using ex
  exact assemble hT j (f := f) hf'

end Flows.Billiards3D.Section.Polygon
end
