import Flows.Billiards3D.Visibility.TransitionTriangle

/-! # Finiteness of the first-flight search and strict clearance -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Visibility
open Table Curvature Pencil Metric
local notation "X" => E3 × E3
variable {T : Table} {x y : X} {a b c : Label T} {s t : ℝ} {m : Fin T.k}

/-- One finite search set covers all directions and all starting points
on the fixed lift, including both endpoints of each first flight. -/
theorem finite_targets (hT : T.FiniteHorizon) (m : Fin T.k) :
    {b : Label T | ∃ x ∈ T.MPos, x ∈ T.onO (m,0) ∧
      ∃ t ∈ Icc 0 (T.tau1 x), touch b x t}.Finite := by
  obtain ⟨L,hL⟩ := Table.exists_tau1_le hT
  refine (T.finite_near (T.ctr m 0) fun j => T.radius m + L + T.radius j).subset ?_
  rintro b ⟨x,hx,ha,t,ht,hb⟩
  have ht' := ht.2.trans (hL x (M_subset_Omega (MPos_subset_M hx))).2
  show ‖T.ctr m 0 - T.ctr b.1 b.2‖ ≤ T.radius m + L + T.radius b.1
  have h₁ : ‖T.ctr m 0 - x.1‖ = T.radius m := (norm_sub_rev _ _).trans ha
  have h₂ : ‖t • x.2‖ = t := by rw [norm_smul,hx.1,mul_one,Real.norm_of_nonneg ht.1]
  have he : T.ctr m 0 - T.ctr b.1 b.2 = (T.ctr m 0 - x.1 - t • x.2) +
      (x.1 + t • x.2 - T.ctr b.1 b.2) := by abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add h₁.le (h₂.le.trans ht'))) (le_of_eq hb))

theorem strict_clear (hx : x ∈ T.MPos) (ht : t ∈ Ioo 0 (T.tau1 x)) (d : Label T)
    (hd : ¬ touch d x t) : T.radius d.1 < ‖x.1 + t • x.2 - T.ctr d.1 d.2‖ := by
  have ho := Table.M_subset_Omega (Table.MPos_subset_M hx)
  have hp := Table.flow0_mem_Omega ho ht.1.le (fun h => ht.2.not_ge h.2)
  exact lt_of_le_of_ne (Table.mem_config_iff.mp hp.1 d.1 d.2) (Ne.symm hd)

end Visibility
end Flows.Billiards3D.Section.Polygon
end
