import Flows.Billiards3D.Rectangles.SmallCoordinate
import Flows.Billiards3D.Rectangles.SmallProjection

/-! # SmallReach -/

open Billiard3D Real Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {β a K D e C lam : ℝ}

namespace Block
variable {W : Window.Data T} {p : Coordinates} {z : A.I × A.J}

/-- A uniform bound for the distance of
a point of the product from the reference point. -/
def reach (T : Table) (D : ℝ) := (1+D)*(2*(3*(1+offset T)))

/-- The image of a cube has small diameter in
the section. The constant uses the fixed chart bound. -/
theorem patch_distance (hU : A.Q ⊆ W.source S)
    (hK : 3*(1+offset T) ≤ K) (he : 0 ≤ e)
    (hz : z ∈ A.patch (W.chart S hK) p e) {w : A.I × A.J}
    (hw : w ∈ A.patch (W.chart S hK) p e) :
    dist (A.point z) (A.point w) ≤ 2*(3*(1+offset T))*e := by
  let L := 3*(1+offset T)
  have hl : 0 ≤ L := by unfold L; have := offset_pos W.horizon; positivity
  let U := W.chart S (le_refl L)
  have hv (v : A.I × A.J) : A.point v ∈ U.domain ∩ surface S :=
    ⟨hU (A.chart v).property,regular_subset S (A.point_regular v)⟩
  refine (U.bound _ (hv z) _ (hv w)).2.trans ?_
  rw [mul_comm 2,mul_assoc _ 2 e]
  exact mul_le_mul_of_nonneg_left (cube_bound he hz hw) hl

/-- Whole distance. -/
theorem whole_distance (hU : A.Q ⊆ W.source S)
    (hK : 3*(1+offset T) ≤ K) (he : 0 ≤ e)
    (hz : z ∈ A.patch (W.chart S hK) p e)
    (hD : 0 < D)
    (hj : ∀ a b : A.I × A.J, dist (A.point (b.1,a.2)) (A.point a) ≤
        D * dist (A.point a) (A.point b))
    {x : A.I} {y : A.J} (hx : x ∈ Prod.fst '' A.patch (W.chart S hK) p e)
    (hy : y ∈ Prod.snd '' A.patch (W.chart S hK) p e) :
    dist (A.point z) (A.point (x,y)) ≤ reach T D*e := by
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  have h := patch_distance hU hK he hz hw
  have hh := (hj w v).trans (mul_le_mul_of_nonneg_left (patch_distance hU hK he hw hv) hD.le)
  rw [dist_comm] at hh
  refine (dist_triangle _ (A.point w) _).trans ((add_le_add h hh).trans_eq ?_)
  unfold reach
  ring

end Block

end Flows.Billiards3D.Section
