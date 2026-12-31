import Flows.Billiards3D.Landing.DiskSumScale
import Flows.Framework.Plaques.LipschitzPlaques

/-! # A single phase function for a finite family of disks -/

open Billiard3D MeasureTheory Set Metric Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion

variable {T : Table} {hT : T.FiniteHorizon} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
  {z : E2} {m ψ : E2 → ℝ} {κ : ℝ → ℝ} {G : Phase T → ℝ} {δ e C L B t : ℝ}

variable {s : Finset E2} {c : E2 → ℝ} {A D K : ℝ}

/-- Summation with signed coefficients. -/
theorem disk_sum_bound (hc : ∑ z ∈ s, |c z| ≤ B) {f : E2 → ℝ} (hD : 0 ≤ D)
    (hf : ∀ z ∈ s, ‖f z‖ ≤ D) : ‖∑ z ∈ s, c z * f z‖ ≤ B * D := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun z => |c z| * D) ?_).trans ?_
  · intro z hz
    rw [norm_mul,Real.norm_eq_abs (c z)]
    exact mul_le_mul_of_nonneg_left (hf z hz) (abs_nonneg _)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc hD

/-- Lipschitz bound for the disk sum.
Use the sum of absolute coefficients in both parts of the norm. -/
theorem disk_sum_lip (hc : ∑ z ∈ s, |c z| ≤ B) (hK : 0 ≤ K)
    {ρ : E2 → Phase T → ℝ} (hρ : ∀ z ∈ s, HolderControl (ρ z) 1 K) :
    HolderControl (fun x => ∑ z ∈ s, c z * ρ z x) 1 (B*K) := by
  have hb := (Finset.sum_nonneg (fun z (_ : z ∈ s) => abs_nonneg (c z))).trans hc
  refine ⟨mul_nonneg hb hK,fun x => disk_sum_bound hc hK (fun z hz => (hρ z hz).bound x),?_⟩
  intro x y
  rw [← Finset.sum_sub_distrib,mul_assoc]
  simp_rw [← mul_sub]
  exact disk_sum_bound hc (by positivity) (fun z hz => (hρ z hz).variation x y)

/-- One density for all tests.
The lower time threshold is independent of the disk center. -/
theorem disk_sum (hc : ∑ z ∈ s, |c z| ≤ B) (hK : 0 ≤ K) (hD : 0 ≤ D) (hd : 0 < δ)
    (v : E2 → (Phase T → ℝ) → ℝ → ℝ)
    (hf : ∀ z ∈ s, ∃ ρ : Phase T → ℝ, HolderControl ρ 1 K ∧
      ∀ G L, FlowTest (flow hT) L G → ∀ t, A ≤ t →
        |v z G t - ∫ p, ρ p * G ((flow hT).act t p) ∂vol hT| ≤ D * L * δ) :
    ∃ ρ : Phase T → ℝ, HolderControl ρ 1 (B*K) ∧
      ∀ G L, FlowTest (flow hT) L G → ∀ t, A ≤ t →
        |(∑ z ∈ s, c z * v z G t) -
          ∫ p, ρ p * G ((flow hT).act t p) ∂vol hT| ≤ B * (D * L * δ) := by
  choose! ρ hρ he using hf
  refine ⟨_,disk_sum_lip hc hK hρ,fun G L hg t ht => ?_⟩
  have : IsFiniteMeasure (vol hT) := ⟨by rw [vol_unit]; exact ENNReal.one_lt_top⟩
  have hL := zero_le_one.trans hg.constant
  have hi (z) (hz : z ∈ s) :
      Integrable (fun p => c z * (ρ z p * G ((flow hT).act t p))) (vol hT) :=
    ((hρ z hz).product hg.holder one_pos one_pos (flow hT) t).const_mul _
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum s hi,← Finset.sum_sub_distrib,← Real.norm_eq_abs]
  simp_rw [integral_const_mul,← mul_sub]
  exact disk_sum_bound hc (by positivity) (fun z hz => by
    rw [Real.norm_eq_abs]
    simpa only [mul_assoc] using he z hz G L hg t ht)

end Flows.Billiards3D.Front.Rotation
