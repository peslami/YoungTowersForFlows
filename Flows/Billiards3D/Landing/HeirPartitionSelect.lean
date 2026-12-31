import Flows.Billiards3D.Landing.HeirPartitionWeight

/-! # Selecting disks away from the boundary -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

open Angular
open scoped RealInnerProductSpace
variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h K : ℝ}

variable {δ R : ℝ} {z x : E2}

/-- Range of the advanced chart.
The radius is independent of the heir. -/
theorem radius (a : Centered P ℓ F h) (hx : x ∈ ℓ.D) :
    ‖project F ℓ x‖ ≤ 4*h := by
  have hh : 0 < h := by linarith [a.small,P.δ_pos]
  have ht := a.flight hx
  have hp : ‖ℓ.pos x-ℓ.pos 0‖ < P.δ := by
    rw [(a.graph.smallLeaf P.a_pos.le).pos_zero]
    exact a.graph.dist_lt hx
  have he := a.point_eq hx
  rw [Plane.Q,add_comm] at he
  rw [← F.E.norm_map,eq_sub_of_add_eq he,point,a.origin,add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  have hl := norm_sub_le (arrival F ℓ x • ℓ.vel x) (h • F.N)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.1.le,Real.norm_of_nonneg hh.le,
    ℓ.norm_vel,F.unit,mul_one,mul_one] at hl
  linarith [a.small,(abs_le.mp ht.2).2]

/-- Rejected disks lie over the boundary layer. -/
theorem inside (a : Centered P ℓ F h) (hx : x ∈ ℓ.D) (hR : 1 ≤ R) (hd : 0 < δ)
    (he : x ∉ ℓ.layer ((R+1)*δ)) (hw : project F ℓ x ∈ ball z δ) :
    ball z (R*δ) ⊆ domain F ℓ := by
  have hi : ball x ((R+1)*δ) ⊆ ℓ.D := by
    intro y hy
    by_contra hn
    apply he
    refine ⟨hx,(infDist_le_dist_of_mem (show y ∈ ℓ.Dᶜ from hn)).trans ?_⟩
    rw [dist_comm]
    exact (mem_ball.mp hy).le
  have hh := ball_subset_image (mul_pos (by linarith : 0 < R+1) hd) zero_lt_one
    (fun y hy => (a.smooth (hi hy)).2) (fun y hy w hw => by
      rw [one_mul]; exact (ℓ.norm_sub_le_norm_pos_sub y w).trans (a.expand (hi hy) (hi hw)))
  rw [one_mul] at hh
  refine Subset.trans ?_ (hh.trans (Set.image_mono hi))
  intro y hy
  rw [mem_ball,add_mul,one_mul]
  exact (dist_triangle y z _).trans_lt (add_lt_add (mem_ball.mp hy)
    (by rw [dist_comm]; exact mem_ball.mp hw))

/-- Selected disk family.
Outside the boundary layer the retained functions still sum to one. -/
structure Cover (F : Plane) (ℓ : StdPair) (δ R : ℝ) (s : Finset E2) (m : E2 → E2 → ℝ) : Prop where
  chosen : ∀ z ∈ s, ball z (R*δ) ⊆ domain F ℓ
  le : ∀ x ∈ ℓ.D, (∑ z ∈ s, (δ/2)^2 * m z (project F ℓ x)) ≤ 1
  eq : ∀ x ∈ ℓ.D, x ∉ ℓ.layer ((R+1)*δ) →
    (∑ z ∈ s, (δ/2)^2 * m z (project F ℓ x)) = 1

/-- Existence of a selected family. -/
theorem select_card (a : Centered P ℓ F h) (hd : 0 < δ) (hR : 1 ≤ R) :
    ∃ s, Cover F ℓ δ R s (dilate tile 2 (δ/2)) ∧
      (δ ≤ 1 → (s.card : ℝ) ≤ (16*h+3)^2/δ^2) := by
  classical
  let N := ⌊4*h/(δ/2)⌋₊ + 1
  have hN : 4*h/(δ/2) < (N:ℝ) := by simpa [N] using Nat.lt_floor_add_one (4*h/(δ/2))
  have hn := (div_lt_iff₀ (half_pos hd)).mp hN
  rw [mul_comm (N:ℝ)] at hn
  let t := Finset.range (2*N+1)
  let S := (t ×ˢ t).image (center (δ/2) N)
  let s := S.filter (fun z => ball z (R*δ) ⊆ domain F ℓ)
  have he (x) (hx : x ∈ ℓ.D) := lattice (half_pos hd) N _ ((radius a hx).trans hn.le)
  refine ⟨s,⟨fun z hz => (Finset.mem_filter.mp hz).2,?_,?_⟩,?_⟩
  case refine_3 =>
    intro hδ
    have hh : 0 < h := by linarith [a.small,P.δ_pos]
    have hw := (le_div_iff₀ (half_pos hd)).mp (Nat.floor_le
      (show 0 ≤ 4*h/(δ/2) by positivity))
    have hl : (↑(2*N+1) : ℝ)*δ ≤ 16*h+3 := by unfold N; push_cast; linarith
    have hb : s.card ≤ (2*N+1)^2 := by
      apply (Finset.card_le_card (show s ⊆ S from Finset.filter_subset _ _)).trans
      exact Finset.card_image_le.trans (by simp [t,pow_two])
    refine (Nat.cast_le.mpr hb).trans ?_
    rw [Nat.cast_pow,le_div_iff₀ (pow_pos hd 2),← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hl 2
  · intro x hx
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) ?_).trans_eq (he x hx)
    intro z _ _
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (tile_bounds.2.1 _))
  intro x hx h
  refine (Finset.sum_subset (Finset.filter_subset _ S) ?_).trans (he x hx)
  intro z hz hn
  by_contra hh
  apply hn
  apply Finset.mem_filter.mpr
  refine ⟨hz,inside a hx hR hd h ?_⟩
  have hy := support tile_bounds.2.2 (half_pos hd) (mul_ne_zero_iff.mp hh).2
  simpa [mem_ball,two_mul] using hy

/-- Selection without the count. -/
theorem select (a : Centered P ℓ F h) (hd : 0 < δ) (hR : 1 ≤ R) :
    ∃ s, Cover F ℓ δ R s (dilate tile 2 (δ/2)) := by
  obtain ⟨s,hs,_⟩ := select_card a hd hR
  exact ⟨s,hs⟩

end Flows.Billiards3D.Front.Rotation.Partition
