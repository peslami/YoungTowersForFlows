import Flows.Billiards3D.Transport.WeakCut

/-! # Earlier section coordinates in a retained chart -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk

variable {D : Disk} {U : Bounds} {l : ℝ} {k i : ℕ} {m : StdPair}
    {ψ : E2 → E2} {x y : E2}

/-- Variation of the initial position and velocity.
The tilt is fixed when the foot varies over the disk. -/
theorem Ready.plane_gap (h : D.Ready U) (hl : l ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ ball D.z D.δ) (hy : y ∈ ball D.z D.δ) :
    ‖D.pos 0 (x,l)-D.pos 0 (y,l)‖ ≤ (1+3*U.L)*‖x-y‖ := by
  have ha := (h.inside (p := (x,l)) hl).le.trans (h.aperture.2.trans h.radius.2)
  obtain ⟨hp,hp'⟩ := unit D.F (Rotation.inside (h.regular.small x hx) ha)
  obtain ⟨hq,hq'⟩ := unit D.F (Rotation.inside (h.regular.small y hy) ha)
  have he := direction_inverse D.F hp hq hp' hq'
  rw [project_lift,project_lift,slope,slope,add_sub_add_right_eq_sub] at he
  simp only [pos,sectionMap,History.raw,Guard.state,↓reduceIte,velocity,Prod.norm_def,
    Prod.fst_sub,Prod.snd_sub,Plane.Q,add_sub_add_left_eq_sub,← map_sub,
    LinearIsometry.norm_map,max_le_iff]
  have hh := mul_nonneg U.nonneg.2.2.2 (norm_nonneg (x-y))
  exact ⟨by linarith,he.trans (by linarith [h.regular.gap hx hy,norm_nonneg (x-y)])⟩

/-- Regularity at an earlier retained section. -/
theorem Ready.slice_deriv (h : D.Ready U) (hl : l ∈ Ioo (0:ℝ) 1)
    (hc : (x,l) ∈ D.live (k+1)) (hi : i ≤ k) :
    DifferentiableAt ℝ (D.sectionMap i l) x := by
  have hs : (x,l) ∈ D.live i := History.retained_mono (by omega : i ≤ k+1) hc
  exact (h.smooth hs.1 hl (subset_closure hs)).slice.differentiableAt one_ne_zero

/-- Variation on a descendant chart. -/
theorem Ready.leaf_gap (h : D.Ready U) (hl : l ∈ Ioo (0:ℝ) 1)
    (g : D.Leaf l k U.K U.M U.C m ψ) (hx : x ∈ m.D) (hy : y ∈ m.D) (hi : i ≤ k) :
    ‖D.pos i (ψ x,l)-D.pos i (ψ y,l)‖ ≤
      max ((1+3*U.L)*U.M) (2*U.P.Kf) * U.P.νs U.P.a^(k-i) * ‖x-y‖ := by
  rw [← h.params]
  have hν := D.P.νs_pos D.P.a_pos
  have hf := zero_le_one.trans D.P.one_le_Kf
  have hL := U.nonneg.2.2.2
  rcases Nat.eq_zero_or_pos i with rfl|hi'
  · refine (h.plane_gap hl (g.mem x hx) (g.mem y hy)).trans
      ((mul_le_mul_of_nonneg_left (g.contraction x hx y hy) (by positivity : 0 ≤ 1+3*U.L)).trans ?_)
    rw [Nat.sub_zero,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (norm_nonneg _)
  refine (g.inverse i hi' hi x hx y hy).trans ?_
  refine (mul_le_mul_of_nonneg_left
    ((g.pair.std.isGen.graph.smallLeaf D.P.a_pos.le).norm_pos_sub_le hy hx)
    (by positivity : 0 ≤ D.P.Kf*D.P.νs D.P.a^(k-i))).trans ?_
  rw [← mul_assoc,mul_comm _ (2:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity)) (norm_nonneg _)

/-- Uniform derivative of earlier positions.
The contraction exponent counts the sections between the two indices. -/
theorem position_bound (U : Bounds) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {D : Disk}, D.Ready U → ∀ {l : ℝ}, l ∈ Ioo (0:ℝ) 1 →
    ∀ {k : ℕ} {ψ : E2 → E2} {x : E2}, D.At U l k ψ x → (ψ x,l) ∈ D.live (k+1) →
    ∀ i ≤ k, DifferentiableAt ℝ (fun u => D.pos i (ψ u,l)) x ∧
      ‖fderiv ℝ (fun u => D.pos i (ψ u,l)) x‖ ≤ B * U.P.νs U.P.a^(k-i) := by
  let B := max (1+3*U.L) (max ((1+3*U.L)*U.M) (2*U.P.Kf))
  have hL := U.nonneg.2.2.2
  have hB : 0 ≤ B := (by positivity : 0 ≤ 1+3*U.L).trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro D h l hl k ψ x ha hc i hi
  have hd := h.slice_deriv hl hc hi
  have hν := U.P.νs_pos U.P.a_pos
  constructor
  · have hψ : DifferentiableAt ℝ ψ x := by
      rcases ha with ⟨_,rfl⟩|⟨m,g,hx⟩
      · exact differentiableAt_id
      exact (g.change.smooth x hx).differentiableAt one_ne_zero
    exact hd.fst.comp x hψ
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  rcases ha with ⟨rfl,rfl⟩|⟨m,g,hx⟩
  · obtain rfl := Nat.eq_zero_of_le_zero hi
    have hx : x ∈ ball D.z D.δ := hc.1
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [Nat.sub_self,pow_zero,mul_one]
    exact (h.plane_gap hl hy hx).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (norm_nonneg _))
  filter_upwards [g.change.domain.mem_nhds hx] with y hy
  exact (h.leaf_gap hl g hy hx hi).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg _))

end Flows.Billiards3D.Front.Rotation.Transport.Disk
