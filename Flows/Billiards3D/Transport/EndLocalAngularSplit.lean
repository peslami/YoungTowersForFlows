import Flows.Billiards3D.Transport.EndLocalSlices
import Flows.Billiards3D.Transport.TransportFrame

/-! # Angular splitting in the original label coordinates -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard Angular Smoothing
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {D : Disk} {k : ℕ} {p : Label} {s ε : ℝ} {H G : J → ℝ}

/-- Splitting in moving coordinates.
The spatial part of the derivative has an additional free tangent. -/
theorem split_angle (h : D.RegularAt k p)
    {i : Fin D.T.k} {z : Fin 3 → ℤ}
    (hc : D.T.IsCol (D.pos k p) i z (D.T.tau1 (D.pos k p))) :
    let L := fderiv ℝ (flowOne (D.T.ctr i z) (D.T.radius i)
      (D.T.tau1 (D.pos k p)+D.P.sf)) (D.pos k p)
    ∃ v : X, L (0,D.angle k p) = L v + (0,D.angle (k+1) p) ∧
      ∃ t : ℝ, fderiv ℝ (D.sectionMap k p.2) p.1 (D.displacement k p) =
        (v,0) + t • (((D.pos k p).2,0),1) := by
  let j := hit hc
  have hr := D.T.radius_pos i
  have hi := hc.inner_normal_neg
  have hh : D.T.nrm (D.contact k p) = j.normal := nrm_eq hc.2.1
  have hk : obstacleK D.T (D.contact k p) = (D.T.radius i)⁻¹ := obstacleK_eq hc.2.1
  have hK : ∀ v, ⟪v,(D.pos k p).2⟫ = 0 →
      0 * ‖v‖^2 ≤ ⟪v,D.K k p v⟫ := fun v _ => by simpa using h.positive v
  obtain ⟨ht,hu,_⟩ := norm_normalMap_le (j.norm_normal hr) h.unit hi
    (inv_pos.mpr hr).le j.τ_nonneg D.P.sf_pos.le le_rfl h.symm h.zero hK
  have hv := (perpendicular (j.norm_normal hr) h.unit hi.ne ht hu h.symm h.zero h.perp).2
  have he := (through_hit j hr h.unit hi D.P.sf_pos.le le_rfl h.symm h.zero hK h.perp).1
  dsimp only [angle,N,displacement]
  rw [hh,hk,act h.perp]
  exact ⟨_,he,h.deriv hv⟩

/-- Lifted state and translated time. -/
def label (D : Disk) (k : ℕ) :=
  liftLabel D.T D.P D.F D.τ D.g D.z D.a D.δ k

/-- Actual values on a disk. -/
theorem label_eq (hu : p.1 ∈ ball D.z D.δ) (hb : p.2 ∈ Ioo (0:ℝ) 1) (k : ℕ) (s : ℝ) :
    D.label k p s = D.sectionMap k p.2 p.1 + ((0,0),s) := by
  have he : diskCoord D.z D.δ p = p :=
    ite_eq_left (show p ∈ ball D.z D.δ ×ˢ Icc (0:ℝ) 1 from ⟨hu,Ioo_subset_Icc_self hb⟩)
  simp [label,liftLabel,Guard.point,he,sectionMap,History.raw]

end Flows.Billiards3D.Front.Rotation.Transport.Disk
