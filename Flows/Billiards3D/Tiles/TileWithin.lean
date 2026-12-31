import Flows.Billiards3D.Rectangles.SmallCube

/-! # TileWithin -/

open Billiard3D Metric Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {C : ℝ}

/-- Every sufficiently small cube meeting the
central part of the chart lies inside its target, and its
section preimage in the chart lies in the prescribed ball. -/
theorem within_chart {K R : ℝ} (U : Chart S K) (hk : 0 < K)
    {p : M} (hp : p ∈ U.domain ∩ surface S) (hr : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ U.domain ∩ surface S, dist z p < r →
      ∀ e : ℝ, 0 < e → e < r → ∀ q : Coordinates, U.coord z ∈ cube q e →
        cube q e ⊆ U.target ∧
        (U.domain ∩ surface S) ∩ U.coord ⁻¹' cube q e ⊆ ball p R := by
  obtain ⟨a,ha,ht⟩ := Metric.isOpen_iff.mp U.target_open _ (U.bijection.mapsTo hp)
  let r := min (a/(2+K)) (R/(2*K+1))
  have h₁ : (2+K)*r ≤ a := (le_div_iff₀' (by positivity)).mp (min_le_left _ _)
  have h₂ : (2*K+1)*r ≤ R := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  refine ⟨r,by unfold r; positivity,?_⟩
  intro z hz hd e he hs q hq
  constructor
  · intro w hw
    apply ht
    rw [mem_ball]
    have h₃ := (U.bound _ hz _ hp).1
    refine (dist_triangle w (U.coord z) (U.coord p)).trans_lt ?_
    linarith only [h₁,mul_lt_mul_of_pos_left hd hk,h₃,Block.cube_bound he.le hw hq,hs]
  rintro w ⟨hw,hc⟩
  rw [mem_ball]
  have h₃ := (U.bound _ hw _ hz).2.trans
    (mul_le_mul_of_nonneg_left (Block.cube_bound he.le hc hq) hk.le)
  refine (dist_triangle w z p).trans_lt ?_
  linarith only [hd,h₂,h₃,mul_lt_mul_of_pos_left hs hk]

end Flows.Billiards3D.Section.Tiles
