module

public import Flows.Anosov.Sections.SectionDisk
public import Flows.Anosov.Visits.RelativeLiftSpeed

/-! # Length bounds for strong lifts -/

@[expose] public section
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M}

/-- A uniform bound for the form on the transverse disk.
Apply the small-segment estimate at parameter zero and use linearity
in the velocity. The center and the velocity may vary independently. -/
theorem pull_bound_near (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target) :
    ∃ D a : ℝ, 0 < D ∧ 0 < a ∧ ∀ u ∈ ball (0:ℝ × ℝ) a,
      ∀ v, |A.pull b u v| ≤ D * ‖v‖ := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (hb.short (z := 0) h₀ (show (0:ℝ) < 1 from zero_lt_one))
  have ha := half_pos hr
  refine ⟨2/(r/2),r/2,by positivity,ha,?_⟩
  intro u hu
  apply Heights.stretch ha (fun v => |A.pull b u v|) (by simp)
  · intro t ht v
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos ht]
  intro v hv
  have hd : dist u 0 < r/2 := hu
  have hs : (u,u+v) ∈ ball ((0:ℝ × ℝ),0) r := by
    rw [mem_ball,Prod.dist_eq,dist_zero_right]
    rw [dist_zero_right] at hd
    exact max_lt (hd.trans (half_lt_self hr))
      (by rw [dist_zero_right]; exact (norm_add_le _ _).trans_lt (by linarith))
  have hh := (@h (u,u+v) hs 0 (left_mem_Icc.mpr zero_le_one)).2.2
  simpa [along,side] using hh.le

/-- Height displacement of a lifted segment. -/
theorem advance_bound {u v : ℝ × ℝ} {D t : ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) 1, |A.along b u v s| ≤ D) :
    |A.advance b u v t - t| ≤ D := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := A.along b u v) (a := (0:ℝ)) (b := 1) (C := D) (by
      intro s hs
      rw [norm_eq_abs]
      exact h s (by simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hs))
  unfold advance height
  rw [sub_right_comm,sub_self,zero_sub,abs_neg]
  simpa [Real.norm_eq_abs] using hi

end Flows.Anosov.Flow
