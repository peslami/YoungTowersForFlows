import Flows.Billiards3D.Chains.AdmissibleScale
/-! # Uniform approximation of a chart by a single chain class -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Patch
open ChartFlux Pencil Metric Curvature Grid
local notation "Z" => Plane × Plane
local notation "X" => E3 × E3
variable {T : Table} {m : Fin T.k} {F G : Frame} {z y : Z} {V W : Set (Z)}
  {e d h K α ε L U : ℝ} {n k : ℕ} {Y : Set (X)}
local notation "sectionMass" => T.muFlat (offset T)

theorem lower_pos (hT : T.FiniteHorizon) (m : Fin T.k) (he : 0 < e) :
    0 < lower T m e := div_pos (mul_pos (low_pos hT m he) cubeCoeff_pos) (by norm_num)

theorem upper_pos (hT : T.FiniteHorizon) (m : Fin T.k) :
    0 < upper T m := mul_pos (high_pos hT m) ballCoeff_pos

theorem approx_cell (hT : T.FiniteHorizon) (he : 0 < e) (hv : Region T m F G e n V)
    (hy : ∀ᵐ x ∂sectionMass, x ∈ Y)
    (hd : 0 < d) (hs : openCube z (2*d) ⊆ V) (hk : 2 ≤ k)
    (ht : h = 2*d/k) (hr : Ready T m e α K h)
    (hε : 0 < ε) (hε' : ε * upper T m < lower T m e) {δ : ℝ}
    (hb : (sectionMass).real (exceptional (sectionMass) (Finset.univ.map (tag k)) (cells T m F G z d)
      (rejected T α (K*h)) ε) ≤ δ*h) :
    ∃ a, (sectionMass).real (box T m F G (openCube z d) \ {x | Chain T Y a x}) ≤
      (sectionMass).real (rejected T α (K*h)) + δ*(128*d*(upper T m/lower T m e)) := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  subst h
  have hk' : 0 < k := by omega
  have hh : 0 < 2*d/k := by positivity
  have hu := upper_pos hT m
  have hl := lower_pos hT m he
  let Q := fun i : Vertex k => box T m F G (tile z d i)
  let B := rejected T α (K*(2*d/k))
  rw [retag] at hb
  have hf (i : Vertex k) : tile z d i ⊆ V := (inside z hd hk i).trans hs
  obtain ⟨a,ha⟩ := cluster (μ:=sectionMass) (R:=Chain T Y) (Q:=Q) (B:=B)
    (fun h => h.symm) (fun h g => h.trans g) hk' (grid_cover hd hk')
    (fun _ => box_meas _ _ _ _ (openCube_meas _ _))
    (lifted_overlap (overlap z hd hk'))
    (mul_pos hl (pow_pos hh 4)) (mul_pos hu (pow_pos hh 4))
    (fun _ _ hij => neighbor hT he hv hd hk hs hij)
    (fun i => upper_bound hT hv hh (hf i)) hε
    (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hε' (pow_pos hh _))
    (fun i => hr F G (Grid.center z d i) Y hy (fun u h => hv.incidence _ (hf i h)))
  refine ⟨a,ha.trans (add_le_add le_rfl ?_)⟩
  rw [mul_div_mul_right _ _ (pow_pos hh 4).ne']
  have hp : 0 < upper T m/lower T m e := div_pos hu hl
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 64*k)) hp.le) ?_
  have hn : (k:ℝ) ≠ 0 := by positivity
  apply le_of_eq
  field_simp
  ring

end Patch
end Flows.Billiards3D.Section.Polygon
end
