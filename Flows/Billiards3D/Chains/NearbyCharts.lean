import Flows.Billiards3D.Chains.Scales
import Flows.Billiards3D.Chains.Anchor
/-! # Diameter and incidence of a chart cell -/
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

theorem cap_dist (F : Frame) (x y : Plane) : ‖cap F x - cap F y‖ ≤ 2*‖x-y‖ := by
  let p := F.v + F.lift x
  let q := F.v + F.lift y
  have hp : 1 ≤ ‖p‖ := len _ _
  have hq : 1 ≤ ‖q‖ := len _ _
  have ep : ‖p‖ • cap F x = p := smul_inv_smul₀ (by linarith : ‖p‖ ≠ 0) p
  have eq : ‖q‖ • cap F y = q := smul_inv_smul₀ (by linarith : ‖q‖ ≠ 0) q
  have he : ‖p-q‖ = ‖x-y‖ := by
    simp only [p,q,add_sub_add_left_eq_sub,← map_sub,F.lift_norm]
  calc
    _ ≤ ‖‖p‖ • (cap F x - cap F y)‖ := by
      rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
      exact le_mul_of_one_le_left (norm_nonneg _) hp
    _ = ‖p-q + (‖q‖-‖p‖) • cap F y‖ := by rw [smul_sub,sub_smul,ep,eq]; congr 1;abel
    _ ≤ _ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,cap_unit,mul_one,Real.norm_eq_abs,abs_sub_comm]
      linarith [abs_norm_sub_norm_le p q]

theorem normal_coord (T : Table) (m : Fin T.k) (F G : Frame) (y : Z) :
    T.nrm (coordAt (T:=T) (m,0) F G y).1 = cap F y.1 := by
  rw [Table.nrm_eq (coord_sphere (T:=T) (m,0) F G y)]
  simp only [coordAt,pair,add_sub_cancel_left,inv_smul_smul₀ (T.radius_pos m).ne']

def chartWidth (T : Table) (m : Fin T.k) := 4*(T.radius m + 1)
theorem close (hT : T.FiniteHorizon) (hh : 0 < h)
    {w u : Orbit T} (hw : w.ball 0 = (m,0)) (hu : u.ball 0 = (m,0))
    (hw' : w.atSection 0 ∈ box T m F G (openCube z h))
    (hu' : u.atSection 0 ∈ box T m F G (openCube z h)) :
    ‖w.q 0-u.q 0‖ ≤ chartWidth T m*h ∧ ‖w.v 0-u.v 0‖ ≤ chartWidth T m*h := by
  have rep (v : Orbit T) (hb : v.ball 0 = (m,0))
      (hc : v.atSection 0 ∈ box T m F G (openCube z h)) :
      ∃ y ∈ ball z h, v.col 0 = coordAt (T:=T) (m,0) F G y := by
    have hs := v.sphere 0
    rw [hb] at hs
    rw [v.shifted hT] at hc
    obtain ⟨_,y,hy,he⟩ := (box_iff F G m m (x:=v.col 0) hs).mp hc
    exact ⟨y,circumscribed z hh (open_sub_closed _ _ hy),he.symm⟩
  obtain ⟨x,hx,h₁⟩ := rep w hw hw'
  obtain ⟨y,hy,h₂⟩ := rep u hu hu'
  have hd := (dist_triangle_right x y z).trans_lt (add_lt_add (mem_ball.mp hx) (mem_ball.mp hy))
  have hp := (le_max_left (dist x.1 y.1) (dist x.2 y.2)).trans hd.le
  have hv := (le_max_right (dist x.1 y.1) (dist x.2 y.2)).trans hd.le
  rw [dist_eq_norm] at hp hv
  change ‖(w.col 0).1-(u.col 0).1‖ ≤ _ ∧ ‖(w.col 0).2-(u.col 0).2‖ ≤ _
  rw [h₁,h₂]
  simp only [coordAt,pair,add_sub_add_left_eq_sub,← smul_sub,norm_smul,
    Real.norm_of_nonneg (T.radius_pos m).le,chartWidth]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left ((cap_dist F x.1 y.1).trans
      (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))) (T.radius_pos m).le]
  nlinarith [cap_dist G x.2 y.2,T.radius_pos m]

end Patch
end Flows.Billiards3D.Section.Polygon
end
