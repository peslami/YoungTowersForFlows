import Flows.Billiards3D.Transport.EndLocalAngularBranch

/-! # Angular density at a single return -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard Angular Smoothing
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {D : Disk} {k : ℕ} {p : Label} {s ε : ℝ} {H G : J → ℝ}

/-- Tilt derivative with scalar weight. -/
theorem scale_test (H : J → ℝ) (y : J) (a : E3) (r : ℝ) :
    angularTest H y (r • a) = r * angularTest H y a := by
  unfold angularTest
  rw [show (((0:E3),r • a),(0:ℝ)) = r • (((0:E3),a),(0:ℝ)) by simp,map_smul,smul_eq_mul]

/-- Weights on consecutive sections. -/
theorem next_weight (D : Disk) (k : ℕ) (p : Label) :
    D.weight (k+1) p = D.weight k p * D.cut k p := by
  simp [weight,Finset.prod_range_succ,mul_assoc]

/-- Nonvanishing implies all earlier cutoffs are nonzero. -/
theorem weight_prefix (hn : D.weight k p ≠ 0) (i : ℕ) (hi : i < k) : D.cut i p ≠ 0 := by
  intro hz
  exact hn (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.mpr hi) hz))

/-- The cutoff agrees with its label extension. -/
theorem cut_label (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1) (k : ℕ) : χ D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ k p = D.cut k p := by
  unfold χ cut
  simp only [Function.comp_apply]
  rw [point_eq (u := p.1) (l := p.2) hu (Ioo_subset_Icc_self hl)]
  rfl

/-- Weighting the test derivative.
At a vanishing cutoff the tangent term disappears before differentiation. -/
theorem weight_angle (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (h : D.weight k p ≠ 0 →
      ∃ a : ℝ, angularTest G (D.label k p s) (D.angle k p) =
        cutJet D.T D.P (decide (k=0)) (width D.δ D.e D.θ k) (D.pos k p) (D.angle k p) *
        H (D.label (k+1) p s) + D.cut k p * a ∧
      (D.cut k p ≠ 0 → a = fderiv ℝ (fun u => H (D.label (k+1) (u,p.2) s)) p.1
        (D.displacement k p) + angularTest H (D.label (k+1) p s) (D.angle (k+1) p))) :
    angularTest G (D.label k p s) (D.v k p) =
      angularTest H (D.label (k+1) p s) (D.v (k+1) p) +
      D.Z k p * H (D.label (k+1) p s) +
      fderiv ℝ (fun u => H (D.label (k+1) (u,p.2) s)) p.1 (D.Y k p) := by
  simp only [v,Z,Y,hl,↓reduceIte,scale_test,map_smul,smul_eq_mul,next_weight]
  by_cases hn : D.weight k p = 0
  · simp [hn]
  obtain ⟨a,ha,ha'⟩ := h hn
  rw [ha]
  by_cases hc : D.cut k p = 0
  · simp [hc,mul_assoc]
  rw [ha' hc]
  ring

end Flows.Billiards3D.Front.Rotation.Transport.Disk
