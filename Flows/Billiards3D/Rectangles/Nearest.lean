import Flows.Billiards3D.Flow.Phase

/-! # Nearest -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Motion

variable {T : Table} {x y : E3 × E3} {s t : ℝ}


open Volume
local notation "X" => E3 × E3

/-- Nonzero lattice translations move states by at least one. -/
theorem lattice_lower (v : Fin 3 → ℤ) (hv : v ≠ 0) (y : X) : 1 ≤ dist y (tshift v y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have he : (1:ℝ) ≤ |(v i : ℝ)| := by
    exact_mod_cast Int.one_le_abs hi
  rw [Prod.dist_eq]
  refine le_max_of_le_left ?_
  change 1 ≤ dist y.1 (y.1 + lattice v)
  rw [dist_eq_norm,sub_add_cancel_left,norm_neg]
  exact he.trans (abs_le_norm_lattice v i)

/-- On a chart of diameter at most half a lattice spacing,
the lifted and projected metrics agree exactly. -/
theorem nearest (hT : T.FiniteHorizon) (hx : x ∈ physical T) (hy : y ∈ physical T)
    (h : dist x y ≤ 1/2) : dist (project hT x) (project hT y) = dist x y := by
  rw [project_dist hT x hx y hy]
  apply le_antisymm
  · refine ciInf_le_of_le ⟨0,forall_mem_range.mpr fun _ => dist_nonneg⟩ 0 ?_
    simp [tshift,lattice_zero]
  refine le_ciInf fun v => ?_
  by_cases hv : v = 0
  · simp [hv,tshift,lattice_zero]
  have he := (lattice_lower v hv y).trans (dist_triangle y x (tshift v y))
  rw [dist_comm y x] at he
  linarith

end Flows.Billiards3D.Motion
