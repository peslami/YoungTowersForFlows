module

public import Flows.Anosov.Geometry.HeightsCompareTimes
public import Flows.Anosov.Plante.PlanteLift

/-! # Small sides of a lifted rectangle -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Heights
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M} {z : ℝ × ℝ} {r : ℝ}

/-- Controlled neighborhood.
Require both kinds of side lifts to stay inside the box with common coordinate bounds. -/
structure Neighborhood (A : Flow M) (b : Chart M) (z : ℝ × ℝ) (r : ℝ) where
  ρ : ℝ
  ε : ℝ
  C : ℝ
  radius : 0 < ρ
  height : 0 < ε
  bound : 0 < C
  size : 2*ρ ≤ 1
  short : 2*ε ≤ r
  lifts : ∀ u ∈ ball z ρ, ∀ v ∈ ball z ρ, Plante.ShortLift A b u v 0 ∧
    |A.advance b u v 0| < ε
  control : ∀ u ∈ ball z ρ, ∀ v ∈ ball z ρ, ∀ t : ℝ, |t| < ε →
    (u,t) ∈ b.target ∧ dist (A.act t (disk b u)) (A.act t (disk b v)) ≤ C * dist u v

/-- Choice of a neighborhood.
Shrink the disk around the reference point to control the lifted segments. -/
theorem neighborhood (hb : A.Adapted b) (hz : (z,(0:ℝ)) ∈ b.target)
    (hr : 0 < r) : Nonempty (Neighborhood A b z r) := by
  obtain ⟨C,s,hC,hs,h⟩ := chart_bound hb hz
  obtain ⟨a,ha,h'⟩ := Metric.isOpen_iff.mp b.open_target _ hz
  let ε := min (r/2) (min s a)
  have he : 0 < ε := lt_min (half_pos hr) (lt_min hs ha)
  have hu : Tendsto Prod.fst (𝓝 (z,z)) (𝓝 z) := continuousAt_fst
  have hv : Tendsto Prod.snd (𝓝 (z,z)) (𝓝 z) := continuousAt_snd
  have ht : Tendsto (fun _ => (0:ℝ)) (𝓝 (z,z)) (𝓝 0) := tendsto_const_nhds
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp ((Plante.small hb hz hu hv ht).and
    ((hb.advance_limit hz hu hv ht).abs.eventually (gt_mem_nhds (by simpa using he))))
  let ρ := min (1/2:ℝ) (min d ε)
  have hp : 0 < ρ := lt_min (by norm_num) (lt_min hd he)
  have hm : ρ ≤ min d ε := min_le_right _ _
  refine ⟨⟨ρ,ε,C,hp,he,hC,?_,?_,?_,?_⟩⟩
  · linarith only [show ρ ≤ 1/2 from min_le_left _ _]
  · linarith only [show ε ≤ r/2 from min_le_left _ _]
  · intro u hx v hy
    have hh := hm.trans (min_le_left _ _)
    exact @hd' (u,v) (by rw [mem_ball,Prod.dist_eq]
                         exact max_lt (lt_of_lt_of_le hx hh) (lt_of_lt_of_le hy hh))
  intro u hx v hy t ht
  have hk {w : ℝ × ℝ} (hw : w ∈ ball z ρ) :
      (w,t) ∈ ball (z,0) s ∧ (w,t) ∈ b.target := by
    have hi : dist (w,t) (z,0) < min s a := by
      rw [Prod.dist_eq,Real.dist_eq,sub_zero]
      exact lt_of_lt_of_le (max_lt (lt_of_lt_of_le hw (hm.trans (min_le_right _ _))) ht)
        (min_le_right _ _)
    exact ⟨(lt_min_iff.mp hi).1,h' (lt_min_iff.mp hi).2⟩
  have hl := h _ (hk hx).1 _ (hk hy).1
  rw [hb.2.2.2.1 _ _ (hk hx).2,hb.2.2.2.1 _ _ (hk hy).2,Prod.dist_eq,
    dist_self,max_eq_left dist_nonneg] at hl
  exact ⟨(hk hx).2,hl⟩

end Flows.Anosov.Flow.Heights
