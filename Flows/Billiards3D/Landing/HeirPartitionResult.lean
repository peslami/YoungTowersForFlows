import Flows.Billiards3D.Landing.DiskReadyKernels
import Flows.Billiards3D.Landing.HeirPartitionEstimate

/-! # Disk approximation on an heir -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

/-- Weighted partition of an heir.
A single choice of smooth kernels works for every parameter set.
Only the error and the coefficient bound depend on the front class. -/
theorem disk_partition : DiskPartition := by
  obtain ⟨C,hC,hk⟩ := kernels
  refine ⟨C,hC,?_⟩
  intro P h K R N hK hR hN
  obtain ⟨B,hB,hj⟩ := area_control P h hK
  let L := max (1 + cost P B N + N) (N*layerCost P*(R+1))
  have hL : 1 + cost P B N + N ≤ L := le_max_left _ _
  have hc : 0 ≤ cost P B N := by
    have := P.c_pos
    have := P.b_pos
    unfold cost variation
    positivity
  refine ⟨L,by linarith,?_⟩
  intro ℓ F f a hp hl hf δ e hd hd' he he'
  obtain ⟨s,hs⟩ := select a hd hR
  have hu := hk hd hd' he he'
  have ha : Prepared P ℓ F h δ R B N f s (dilate tile 2 (δ/2)) := by
    refine ⟨a,hp,hf,hd,hd',hR,hB.le,hs,fun z _ => (hu z).plane,
      fun z _ _ hx => (hu z).disk _ hx,?_⟩
    intro z hz
    exact hj ℓ F a hl _ ((ball_subset_ball (le_mul_of_one_le_left hd.le hR)).trans
      (hs.chosen z hz)) (convex_ball _ _)
  refine ⟨s,coeff F ℓ f δ,dilate tile 2 (δ/2),dilate tile 2 (e/2) 0,dilate hat 1 (δ/2) 0,
    ha.mass.trans (by linarith),hs.chosen,fun z _ => hu z,fun z _ => smooth_kernels hd z,?_⟩
  intro g hg hb
  have hbd := hp.toIsGenStdPair.bdry_nonneg
  refine (ha.approximation hg hb).trans ?_
  rw [mul_add L]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Flows.Billiards3D.Front.Rotation.Partition
