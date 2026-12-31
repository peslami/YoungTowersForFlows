import Flows.Billiards3D.Rotation.SmoothAngular

/-! # The terminal contribution to the rotation estimate -/

open Billiard3D MeasureTheory Set Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Smoothing
open Rotation
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {K : Set J} {M : ℝ} {φ : J → ℝ}

open Guard
local notation "Label" => E2 × ℝ
variable {z : E2} {δ E B : ℝ} {κ : ℝ → ℝ}
    {a : Label → E3} {j : Label × ℝ → J}

/-- Bound from the angular identity.
The two endpoint copies occur only on the left side of the identity. -/
theorem terminal_bound (hc : IsCompact K) (hm : 0 ≤ M) (hl : LocalBound K φ M)
    (hi : ∀ x ∈ K, ∃ r > 0, InjOn (chart x.2) (K ∩ ball x r))
    (hd : 0 < δ) (hk : UnitWeight κ)
    (ha : ∀ᵐ p ∂interiorLabels z δ, ‖a p‖ ≤ E)
    (hs : ∀ᵐ x ∂(interiorLabels z δ).prod volume, a x.1 ≠ 0 → κ x.2 ≠ 0 → j x ∈ K)
    {d : Label × ℝ → ℝ} (hg : Integrable d ((diskLabels z δ).prod volume))
    (hu : ∀ᵐ x ∂(diskLabels z δ).prod volume, d x ≠ 0 → j x ∈ K)
    (hp : Integrable (fun x => d x * φ (j x)) ((diskLabels z δ).prod volume))
    (he : ∀ H : J → ℝ, ContDiff ℝ 1 H → HasCompactSupport H → (∀ x ∈ K, FlatAt H x) →
      Integrable (fun x => d x * H (j x)) ((diskLabels z δ).prod volume) ∧
      (∫ x, d x * H (j x) ∂(diskLabels z δ).prod volume) =
        ∫ x, κ x.2 * angularTest H (j x) (a x.1) ∂(interiorLabels z δ).prod volume) :
    |∫ x, d x * φ (j x) ∂(diskLabels z δ).prod volume| ≤ M*(Real.pi*E) := by
  refine integral_bound hc hm hl hi hg hu hp ?_
  intro H hH h₁ hf B hb h
  obtain ⟨h₂,heq⟩ := he H hH h₁ hf
  exact ⟨h₂,by rw [heq]; exact angular_bound hd hk ha hs hb h⟩

/-- Comparison of the geometric factors.
The cutoff width consumes one factor of the slower contraction. -/
theorem terminal_scale {A L e θ q lam : ℝ} (hd : 0 < δ) (he : 0 < e)
    (ht : 0 < θ) (hq : lam ≤ θ*q) (hl : 0 ≤ lam)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) (n : ℕ) :
    B*L/width δ e θ n * (Real.pi*(A*e*lam^n)) ≤
      (B*(Real.pi*A))*L*Real.sqrt (e/δ)*q^n := by
  have hp : 0 < Real.sqrt (δ*e) := Real.sqrt_pos_of_pos (by positivity)
  have hu : e / Real.sqrt (δ*e) = Real.sqrt (e/δ) := by
    rw [Real.sqrt_div he.le,Real.sqrt_mul hd.le]
    have h₁ := Real.sqrt_pos_of_pos he
    have h₂ := Real.sqrt_pos_of_pos hd
    field_simp
    rw [Real.sq_sqrt he.le]
  unfold width
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hq n) (by positivity : 0 ≤ A*e))
    Real.pi_pos.le) (by positivity : 0 ≤ B*L/(Real.sqrt (δ*e)*θ^n))).trans_eq ?_
  rw [mul_pow,← hu]
  field_simp

end Flows.Billiards3D.Front.Smoothing
