import Flows.Billiards3D.Chains.Cluster
/-! # Lifting grid multiplicity and volume to the section -/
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

theorem sub_box (hw : W ⊆ V) : box T m F G W ⊆ box T m F G V :=
  iUnion_mono fun _ => image_mono (image_mono (image_mono hw))

theorem lifted_overlap {ι : Type*} {I : Finset ι} {P : ι → Set (Z)}
    (hp : BoundedOverlap I P 16) :
    BoundedOverlap I (fun i => box T m F G (P i)) 16 := by
  classical
  intro x
  by_cases h : ∃ i ∈ I, x ∈ box T m F G (P i)
  · obtain ⟨i,_,hi⟩ := h
    obtain ⟨v,_,⟨_,⟨u,_,rfl⟩,rfl⟩,rfl⟩ := mem_iUnion.mp hi
    refine le_trans (Finset.sum_le_sum ?_) (hp u)
    intro j _
    have hu : pair F G (T.ctr m 0) (T.radius m) u ∈ T.onO (m,0) := by
      simpa [tshift,lattice_zero] using lifted (T:=T) F G m u 0
    simp only [indicator,box_periodic T m F G (P j) v,box_iff F G m m hu,
      (pair_emb F G (T.radius_pos m)).injective.mem_set_image, true_and, eq_self]
    exact le_rfl
  push Not at h
  rw [Finset.sum_eq_zero fun i hi => indicator_of_notMem (h i hi) _]
  norm_num

def lower (T : Table) (m : Fin T.k) (e : ℝ) := low T m e * cubeCoeff / 16
def upper (T : Table) (m : Fin T.k) := high T m * ballCoeff

theorem lower_bound (hT : T.FiniteHorizon) (he : 0 < e) (hv : Region T m F G e n V)
    (hh : 0 < h) (hs : openCube z (h/2) ⊆ V) :
    lower T m e * h^4 ≤ (sectionMass).real (box T m F G (openCube z (h/2))) := by
  have hl := (cube_bounds (half_pos hh) (openCube_meas z _) (Subset.refl _) (open_sub_closed z _)).1
  refine le_trans ?_ (box_bounds F G hT m (openCube_meas z _) (hs.trans hv.bounded)
    (fun u hu => hv.incidence u (hs hu))).1
  unfold lower
  convert mul_le_mul_of_nonneg_left hl (low_pos hT m he).le using 1
  ring

theorem upper_bound (hT : T.FiniteHorizon) (hv : Region T m F G e n V)
    (hh : 0 < h) (hs : openCube z h ⊆ V) :
    (sectionMass).real (box T m F G (openCube z h)) ≤ upper T m * h^4 := by
  refine (box_bounds F G hT m (openCube_meas z _) (hs.trans hv.bounded)
    (fun u hu => hv.incidence u (hs hu))).2.trans ?_
  have h₁ := measureReal_mono (μ:=chartVolume) ((open_sub_closed z h).trans (circumscribed z hh))
    measure_ball_lt_top.ne
  rw [ball_volume z hh.le] at h₁
  unfold upper
  convert mul_le_mul_of_nonneg_left h₁ (high_pos hT m).le using 1
  ring

end Patch
end Flows.Billiards3D.Section.Polygon
end
