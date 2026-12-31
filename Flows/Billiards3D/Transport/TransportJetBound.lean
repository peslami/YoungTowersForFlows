import Flows.Billiards3D.Transport.TransportBlock

/-! # Uniform angular derivative of the current cutoff -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open History Guard Angular
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3

namespace Disk
variable {D : Disk} {k : ℕ} {p : Label}

variable {U : Bounds} {i : Fin D.T.k} {z : Fin 3 → ℤ}

variable {l L R : ℝ} {m : StdPair} {ψ : E2 → E2} {x : E2} {V : Set E2}

/-- Current width on a retained label. -/
theorem Ready.width_range (h : D.Ready U) (k : ℕ) :
    Guard.width D.δ D.e D.θ k ∈ Ioc (0:ℝ) (1/2) :=
  ⟨width_pos h.radius.1 h.aperture.1 h.decay.1 k,
    (width_le h.radius.1 h.aperture.1 h.decay k).1.trans (h.small.trans (min_le_left _ _))⟩

/-- The previous cosine controls the shift to the section. -/
theorem Ready.previous_cosine (h : D.Ready U) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hc : p ∈ D.live (k+1)) :
    let y := D.pos (k+1) p
    previous D.P y ∈ D.T.MPos ∧
      width D.δ D.e D.θ (k+1) ≤ ⟪y.2,D.T.nrm (previous D.P y).1⟫ := by
  obtain ⟨ho,he,_⟩ := h.omega hc.1 hl k
  rw [he]
  exact retained_section h.adm h.radius.1 h.aperture.1 h.decay
    (h.small.trans (min_le_right _ _)) ho (hc.2.2 k (Nat.lt_succ_self _))

/-- Derivative bound in the physical angular direction. -/
theorem jet_bound (U : Bounds) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {D : Disk}, D.Ready U → ∀ {k : ℕ} {p : Label},
      p.2 ∈ Ioo (0:ℝ) 1 → p ∈ D.live k →
      |cutJet D.T D.P (decide (k=0)) (width D.δ D.e D.θ k) (D.pos k p) (D.angle k p)| ≤
        (B*D.e*Angular.factor U.Q^k)*(width D.δ D.e D.θ k)⁻¹ := by
  obtain ⟨C,hC,hc⟩ := Guard.vertical U.adm
  obtain ⟨A,hA,ha⟩ := cutAngle_bound U.adm
  obtain ⟨B,hB,hb⟩ := angle_size U
  refine ⟨max C A*B,by positivity,?_⟩
  intro D r k p hl hp
  have hu := (r.omega hp.1 hl k).1.2.1
  have hw := (r.angle hp.1 hl hp).1
  have hs := r.width_range k
  have H : |cutJet D.T D.P (decide (k=0)) (width D.δ D.e D.θ k)
      (D.pos k p) (D.angle k p)| ≤
      max C A*‖D.angle k p‖/width D.δ D.e D.θ k := by
    cases k with
    | zero =>
      change |verticalTest (globalCut D.T D.P _) _ _| ≤ _
      rw [r.table,r.params]
      exact (hc hu hw hs).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) hs.1.le)
    | succ k =>
      obtain ⟨⟨_,i,z,he,_⟩,hi⟩ := r.previous_cosine hl hp
      simp only [cutJet,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,↓reduceIte]
      have he' := norm_nrm he
      have hf := (abs_of_pos D.P.sf_pos).le
      rw [r.table,r.params] at hi he' ⊢
      rw [r.params] at hf
      exact (ha hs hu hw he' hi hf).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) hs.1.le)
  rw [div_eq_mul_inv] at H
  exact H.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hb r k p hl hp) (hC.trans (le_max_left _ _))).trans_eq
      (by ring)) (inv_nonneg.mpr hs.1.le))

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
