import Flows.Billiards3D.Geometry.Offset
import Flows.Billiards3D.Rectangles.Nearest
import Flows.Billiards3D.Rectangles.SmallPairMetric

/-! # SmallWindow -/

open Billiard3D Billiard3D.Table Real Set Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {x y : E3 × E3} {r K : ℝ}

/-- Moving to the section and moving back have
the same Lipschitz bound in the lifted space. -/
theorem flow_bound (s : ℝ) (x y : E3 × E3) :
    dist (flow0 s x) (flow0 s y) ≤ (1+|s|)*dist x y := by
  have h := (le_max_left _ _ : dist x.1 y.1 ≤ max (dist x.1 y.1) (dist x.2 y.2))
  have h' := (le_max_right _ _ : dist x.2 y.2 ≤ max (dist x.1 y.1) (dist x.2 y.2))
  rw [Prod.dist_eq,Prod.dist_eq,add_mul,one_mul]
  refine max_le ?_ (h'.trans (le_add_of_nonneg_right (by positivity)))
  change dist (x.1+s•x.2) (y.1+s•y.2) ≤ _
  apply (dist_add_add_le _ _ _ _).trans
  rw [dist_eq_norm (s • _) (s • _),← smul_sub,norm_smul,Real.norm_eq_abs,← dist_eq_norm]
  exact add_le_add h (mul_le_mul_of_nonneg_left h' (abs_nonneg s))

/-- Cancel. -/
theorem cancel (s : ℝ) (x : E3 × E3) : flow0 (-s) (flow0 s x) = x := by
  simp [flow0,neg_smul]

/-- Uncancel. -/
theorem uncancel (s : ℝ) (x : E3 × E3) : flow0 s (flow0 (-s) x) = x := by
  simpa only [neg_neg] using cancel (-s) x

/-- Physical. -/
theorem physical (hT : T.FiniteHorizon) (hx : x ∈ T.Sigma (offset T)) :
    x ∈ T.config ×ˢ Metric.sphere (0 : E3) 1 := by
  have ho := Table.sigma_subset_Omega (offset_pos hT).le hx
  exact ⟨ho.1,by rw [Metric.mem_sphere,dist_zero_right]; exact ho.2.1⟩

/-- In any lifted ball of radius at most one quarter
the quotient preserves the distances between section points. -/
theorem isometry (hT : T.FiniteHorizon) (S : Projection T M)
    (hx : x ∈ T.Sigma (offset T)) (hy : y ∈ T.Sigma (offset T))
    (h : dist x y ≤ 1/2) : dist (S.project x) (S.project y) = dist x y := by
  rw [S.metric _ (physical hT hx) _ (physical hT hy)]
  apply le_antisymm
  · refine ciInf_le_of_le ⟨0,forall_mem_range.mpr fun _ => dist_nonneg⟩ 0 ?_
    simp [tshift,lattice_zero]
  refine le_ciInf fun v => ?_
  by_cases hv : v = 0
  · simp [hv,tshift,lattice_zero]
  have he := (Motion.lattice_lower v hv y).trans (dist_triangle y x (tshift v y))
  rw [dist_comm y x] at he
  linarith only [h,he]

end Flows.Billiards3D.Section.Window
