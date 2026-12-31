import Flows.Billiards3D.Rectangles.SmallCube

/-! # SmallProjection -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {K C D γ a κ e : ℝ}

/-- Points of the block whose image is in the
closed coordinate cube. -/
def patch (A : Block S) (U : Chart S K) (p : Coordinates) (e : ℝ) :=
  {z | U.coord (A.point z) ∈ cube p e}

/-- Point regular. -/
theorem point_regular (A : Block S) (z : A.I × A.J) : A.point z ∈ regular S :=
  A.inside (A.chart z).property

/-- The metric test at one nonexceptional point of
the cube controls every future in the projection. -/
theorem projection {U : Chart S K} {p : Coordinates} {z : A.I × A.J} {m : ℕ}
    (hU : A.Q ⊆ U.domain) (hK : 1 ≤ K) (he : 0 < e)
    (h₁ : A.Q1 H C) (hz : z ∈ A.patch U p e)
    (ht : ∀ w : regular S, dist (A.point z) w.val ≤ 2*K*e →
      Agree (A.orbitAt z) (orbit S w) (Icc (-(m:ℤ)) m)) :
    ∀ x ∈ Prod.fst '' A.patch U p e,
      ∃ y, Agree (A.orbitAt (x,y)) (A.orbitAt (z.1,y)) (Icc 0 m) := by
  rintro _ ⟨w,hw,rfl⟩
  have hq (v : A.I × A.J) : A.point v ∈ U.domain ∩ surface S :=
    ⟨hU (A.chart v).property,regular_subset S (A.point_regular v)⟩
  have hd : dist (A.point z) (A.point w) ≤ 2*K*e := by
    apply (U.bound _ (hq z) _ (hq w)).2.trans
    rw [mul_comm 2 K,mul_assoc]
    exact mul_le_mul_of_nonneg_left (cube_bound he.le hz hw) (zero_le_one.trans hK)
  have ha : Agree (A.orbitAt z) (A.orbitAt w) (Icc (-(m:ℤ)) m) :=
    ht ⟨_,A.point_regular w⟩ hd
  refine ⟨w.2,Agree.trans (ha.symm.mono (Icc_subset_Icc_left (by omega)))
    ((h₁.1 z.1 z.2 w.2).mono Icc_subset_Ici_self)⟩

end Flows.Billiards3D.Section.Block
