import Flows.Billiards3D.Rectangles.SmallPairFrame

/-! # SmallPairMetric -/

open Billiard3D Set Real
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section

namespace PairFrame
variable (F : PairFrame)

/-- Project le. -/
theorem project_le (x y : E3 × E3) : dist (F.coord x) (F.coord y) ≤ dist x y := by
  rw [Prod.dist_eq,Prod.dist_eq]
  apply max_le_max _ (F.v.project_le _ _)
  change dist (F.q.project (x.1-F.o)) (F.q.project (y.1-F.o)) ≤ _
  exact (F.q.project_le _ _).trans_eq (dist_sub_right _ _ _)

/-- Simultaneous control on the two caps. -/
theorem reverse {x y : E3 × E3} (hx : x ∈ F.cap) (hy : y ∈ F.cap) :
    dist x y ≤ 3*dist (F.coord x) (F.coord y) := by
  obtain ⟨⟨h₁,h₂,_⟩,ha,hb⟩ := hx
  obtain ⟨⟨h₃,h₄,_⟩,hc,hd⟩ := hy
  have h := F.q.reverse F.pos ha hc h₁.le h₃.le
  rw [dist_sub_right] at h
  rw [Prod.dist_eq,Prod.dist_eq,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
  exact max_le_max h (F.v.reverse zero_lt_one hb hd h₂.le h₄.le)

end PairFrame
end Flows.Billiards3D.Section
