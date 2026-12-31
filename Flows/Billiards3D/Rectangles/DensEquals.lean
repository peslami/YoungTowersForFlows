import Flows.Billiards3D.Rectangles.DensLimit

/-! # DensEquals -/

open MeasureTheory Set Filter Classical
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Density.Prefix.Family
variable {X Y K : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {H : X × Y → ℝ} {r : ℕ → ℝ}
    {P : Prefix X K} {n : ℕ} {x u : X} (F : P.Family μ ν H r)

variable [Countable K]

/-- For almost every future, each selected point
compares to that future for almost every past. -/
theorem compare_ae :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ∀ n, |F.approx n (x,y)-H (x,y)| ≤ r n := by
  have hc : (pool F.a F.x₀).Countable := (countable_range _).insert _
  have hu : ∀ᵐ x ∂μ, ∀ u ∈ pool F.a F.x₀, ∀ n, P.key n u = P.key n x →
      ∀ᵐ y ∂ν, |H (u,y)-H (x,y)| ≤ r n := by
    rw [ae_ball_iff hc]
    exact fun u h => ae_all_iff.mpr (F.good u h)
  filter_upwards [P.positive_ae μ,hu] with x hx ha
  rw [ae_all_iff]
  intro n
  have hk : P.key n (F.point x n) = P.key n x :=
    retained (show P.live μ x n from hx n) le_rfl F.valid F.x₀
  filter_upwards [F.full,ha _ (P.chosen_mem _ _ _ _ _) n hk] with y hy he
  simpa only [approx,point,ite_eq_left hy] using he

/-- This representative agrees with the initial density
for almost every past at almost every future. -/
theorem equals (hr : ∀ n, 0 ≤ r n) (ht : Tendsto r atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, F.version (x,y) = H (x,y) := by
  filter_upwards [F.compare_ae] with x hx
  filter_upwards [hx] with y hy
  apply tendsto_nhds_unique (F.limit hr ht (x,y))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact (hy n).trans_lt hn

end Flows.Billiards3D.Section.Density.Prefix.Family
