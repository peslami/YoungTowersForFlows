import Flows.Billiards3D.Rotation.RotationVariation

/-! # Uniform geometric bounds on tilted rays -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {T : Table} {P : Params} {h : ℝ}

/-- A common radius for the tilted fronts and their plane states.
The original contact need only be non-incoming. The estimates do not
require the rotated ray to meet the same sphere in negative time. -/
theorem margins (hT : T.Adm P) (hh : 0 < h) (hs : h ≤ P.sf/8) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (i : Fin T.k) (z : Fin 3 → ℤ) (q p : E3)
      (F : Plane) (τ : E2 → ℝ) (g : E2 → E2) (a c u : E2) (t : ℝ),
      ‖q-T.ctr i z‖ = T.radius i → ‖p‖ = 1 → 0 ≤ ⟪q-T.ctr i z,p⟫ →
      t ∈ Icc (P.sf+h) (5*P.sf/4) → |τ u| ≤ h/2 → ‖u-c‖ ≤ 1 →
      ‖g u‖ ≤ 1/2 → F.Q u = q+(t+τ u) • p → velocity F g 0 u = p → ‖a‖ ≤ ε →
      let v := velocity F g a u
      let Q := front F τ g c a u
      ‖v‖ = 1 ∧ Clear T P (Q,v) ∧
      (∀ s ∈ Icc (-P.sf) (2*P.sf), ∀ j w, T.radius j + ε ≤ ‖Q+s • v-T.ctr j w‖) ∧
      -tanS (T.ctr i z) (F.Q u,v) < -P.sf/2 ∧
      ∀ j w, -P.sf/2 ≤ -tanS (T.ctr j w) (F.Q u,v) →
        |tanH (T.ctr j w) (T.radius j) (F.Q u,v)| ≤ ε →
        2*P.sf < -tanS (T.ctr j w) (F.Q u,v) := by
  obtain ⟨δ,hδ,hf⟩ := clear_near hT (half_pos hh)
  obtain ⟨R,hR⟩ := (Set.finite_range T.radius).bddAbove
  let D := 1+2*h+6*P.sf
  let B := 3*(max R 0+2*P.sf)
  have hsf := P.sf_pos
  have hD : 0 < D := by unfold D; positivity
  have hB : 0 < B := by unfold B; positivity
  let ε := min (min (min δ (δ^2)) (1/4)) (min (δ/D) ((P.sf/2)/B))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,?_⟩
  intro i z q p F τ g a c u t hq hp hm ht hτ hu hg heq hv ha v Q
  have h₁ : ε ≤ δ := by unfold ε; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have h₂ : ε ≤ δ^2 := by unfold ε; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have h₃ : ε ≤ 1/4 := (min_le_left _ _).trans (min_le_right _ _)
  have h₄ : ε ≤ δ/D := (min_le_right _ _).trans (min_le_left _ _)
  have h₅ : ε ≤ (P.sf/2)/B := (min_le_right _ _).trans (min_le_right _ _)
  have hv' : ‖v‖ = 1 := (unit F (inside hg (ha.trans h₃))).1
  have hd : ‖v-p‖ ≤ 3*‖a‖ := hv ▸ velocity_gap F hg (ha.trans h₃)
  have hx : front F τ g c 0 u = q + t • p := by
    rw [front,hv,time,inner_zero_left,add_zero,heq,add_smul,← add_assoc,add_sub_cancel_right]
  have hQ : ‖Q-(q+t • p)‖ ≤ (3*|τ u|+‖u-c‖)*‖a‖ := by
    rw [← hx]
    exact front_gap F hg (ha.trans h₃) c τ
  have hcost : ‖Q-(q+t • p)‖ + 2*P.sf*‖v-p‖ ≤ δ := by
    apply le_trans _ ((le_div_iff₀ hD).mp (ha.trans h₄))
    unfold D
    nlinarith only [hQ,mul_le_mul_of_nonneg_left hd hsf.le,
      mul_le_mul_of_nonneg_right (show 3*|τ u|+‖u-c‖ ≤ 1+2*h by linarith) (norm_nonneg a)]
  have hfront := hf i z q p hq hp hm t ⟨by linarith [ht.1],by linarith [ht.2]⟩ Q v hcost
  have htime : t+τ u ∈ Icc (P.sf+h/2) (3*P.sf/2) := by
    constructor <;> linarith [ht.1,ht.2,(abs_le.mp hτ).1,(abs_le.mp hτ).2]
  have hplane := hf i z q p hq hp hm (t+τ u) htime (F.Q u) v (by
    rw [heq,sub_self,norm_zero,zero_add]
    exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) hcost)
  refine ⟨hv',clear_of_margin hδ hfront,fun s hs j w =>
    (add_le_add_right h₁ _).trans (hfront s hs j w),?_,fun j w h₆ h₇ =>
    strip_ahead hδ hplane h₆ (h₇.trans h₂)⟩
  apply previous_behind hq hp hm (show P.sf < t+τ u by linarith [htime.1]) hv'
  rw [heq,sub_self,norm_zero,zero_add]
  apply le_trans _ ((le_div_iff₀ hB).mp (ha.trans h₅))
  unfold B
  have hr : T.radius i ≤ max R 0 := (hR (Set.mem_range_self i)).trans (le_max_left _ _)
  refine (mul_le_mul (by linarith [htime.2] : T.radius i+(t+τ u) ≤ max R 0+2*P.sf) hd
    (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

end Flows.Billiards3D.Front.Rotation
