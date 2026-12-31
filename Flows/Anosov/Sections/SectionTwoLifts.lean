module

public import Flows.Anosov.Sections.SectionLift

/-! # Estimates for consecutive strong lifts -/

@[expose] public section
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M}

/-- Linear speed and height bounds for both successive lifts.
The first segment starts over the center. The height of the second
segment is determined by the first. Both bounds use the same constant. -/
theorem two_lifts (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target) :
    ∃ D a : ℝ, 0 < D ∧ 0 < a ∧
      ∀ u ∈ ball (0:ℝ × ℝ) a, ∀ v ∈ ball (0:ℝ × ℝ) a,
        let t := A.advance b 0 u 0
        A.Inside b 0 u 0 ∧ A.Inside b u v t ∧
        |t| ≤ D * ‖u‖ ∧ |A.advance b u v t - t| ≤ D * ‖v-u‖ ∧
        Relative.Speed A b u v t (D * ‖v-u‖) := by
  obtain ⟨E,d,hE,hd,he⟩ := pull_bound_near hb h₀
  obtain ⟨C,r,hC,hr,hc⟩ := Heights.chart_derivative hb h₀
  let D := max E (C * max 1 E)
  have hu := continuousAt_fst (p := ((0:ℝ × ℝ),(0:ℝ × ℝ)))
  have hv := continuousAt_snd (p := ((0:ℝ × ℝ),(0:ℝ × ℝ)))
  have ht : Tendsto (fun _ => (0:ℝ)) (𝓝 ((0:ℝ × ℝ),(0:ℝ × ℝ))) (𝓝 0) := tendsto_const_nhds
  have hz : Tendsto (fun _ => (0:ℝ × ℝ)) (𝓝 ((0:ℝ × ℝ),(0:ℝ × ℝ))) (𝓝 0) := tendsto_const_nhds
  have hf := hb.advance_limit (z := 0) h₀ hz hu ht
  obtain ⟨s,hs,hw⟩ := Metric.mem_nhds_iff.mp ((hb.inside h₀ hz hu ht).and
    ((hb.inside h₀ hu hv hf).and (hb.close h₀ hu hv hf hr)))
  refine ⟨D,min d s,lt_max_of_lt_left hE,lt_min hd hs,?_⟩
  intro u hu' v hv'
  obtain ⟨ud,us⟩ := lt_min_iff.mp (mem_ball.mp hu')
  obtain ⟨vd,vs⟩ := lt_min_iff.mp (mem_ball.mp hv')
  obtain ⟨hi,hj,hk⟩ := @hw (u,v) (by rw [mem_ball,Prod.dist_eq]; exact max_lt us vs)
  have hl {x y : ℝ × ℝ} (hx : x ∈ ball 0 d) (hy : y ∈ ball 0 d)
      (w : ℝ) (h : w ∈ Icc (0:ℝ) 1) : |A.along b x y w| ≤ E * ‖y-x‖ :=
    he _ (convex_ball 0 d hx hy (sub_nonneg.mpr h.2) h.1 (sub_add_cancel _ _)) _
  have ha : |A.advance b 0 u 0 - 0| ≤ E * ‖u-0‖ :=
    advance_bound (hl (mem_ball_self hd) ud)
  have hD (z : ℝ × ℝ) : E * ‖z‖ ≤ D * ‖z‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  refine ⟨hi,hj,?_,(advance_bound (hl ud vd)).trans (hD _),?_⟩
  · simpa only [sub_zero] using ha.trans (hD _)
  intro w h
  refine ((hc _ (hk w h)).2 (v-u,-A.along b u v w)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right E _) (norm_nonneg _))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Prod.norm_def,norm_neg,Real.norm_eq_abs,max_mul_of_nonneg _ _ (norm_nonneg _),one_mul]
  exact max_le_max le_rfl (hl ud vd w h)

end Flows.Anosov.Flow
