import Flows.Billiards3D.Transport.TransportEndpoints

/-! # Transport of signed weights on stationary labels -/

open Billiard3D MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
variable {C δ e : ℝ} {z a : E2} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}

variable {G : E2 × ℝ → ℝ → ℝ}

local notation "Label" => E2 × ℝ
variable {χ b : ℕ → Label → ℝ} {A B q θ : ℝ}

/-- Current correction. The coefficient already contains
the area normalization. The clock weight is unchanged. -/
def cost (b : ℕ → Label → ℝ) (κ : ℝ → ℝ) (n : ℕ) (p : Label) (s : ℝ) := b n p*κ s

/-- Signed density at each collision index. -/
def iterate (χ b : ℕ → Label → ℝ) (δ : ℝ) (z a : E2) (m : E2 → ℝ) (κ : ℝ → ℝ) :
    ℕ → Label → ℝ → ℝ
  | 0 => seed δ z a m κ
  | n+1 => fun p s => χ n p * iterate χ b δ z a m κ n p s - cost b κ n p s

/-- Support of a correction on the original labels. -/
def Active (χ b : ℕ → Label → ℝ) (m : E2 → ℝ) :=
  ∀ n p, b n p ≠ 0 → p.2 ∈ Ioo (0:ℝ) 1 ∧ p.1 ∈ tsupport m ∧ ∀ i ≤ n, χ i p ≠ 0

/-- The density vanishes off the retained history.
This applies to the endpoint contributions as well as to the interior contribution. -/
theorem iterate_support (h : Active χ b m) (δ : ℝ) (z a : E2) (κ : ℝ → ℝ)
    (n : ℕ) (p : Label) (s : ℝ) (hp : iterate χ b δ z a m κ n p s ≠ 0) :
    p.1 ∈ tsupport m ∧ s ∈ tsupport κ ∧ ∀ i < n, χ i p ≠ 0 := by
  induction n with
  | zero =>
    rw [iterate,seed] at hp
    refine ⟨subset_closure (show p.1 ∈ Function.support m from right_ne_zero_of_mul
      (left_ne_zero_of_mul hp)),?_,by simp⟩
    by_contra hs
    have hk := image_eq_zero_of_notMem_tsupport hs
    have hd := image_eq_zero_of_notMem_tsupport
      (show s ∉ tsupport (deriv κ) from fun h => hs (tsupport_deriv_subset h))
    exact hp (by simp [hk,hd])
  | succ n ih =>
    change χ n p * iterate χ b δ z a m κ n p s - b n p*κ s ≠ 0 at hp
    by_cases hb : b n p*κ s = 0
    · rw [hb,sub_zero] at hp
      obtain ⟨h₁,h₂,h₃⟩ := ih (right_ne_zero_of_mul hp)
      refine ⟨h₁,h₂,fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact left_ne_zero_of_mul hp
      exact h₃ _ hlt
    obtain ⟨_,h₁,h₂⟩ := h _ _ (left_ne_zero_of_mul hb)
    exact ⟨h₁,subset_closure (show s ∈ Function.support κ from right_ne_zero_of_mul hb),
      fun _ hi => h₂ _ (Nat.le_of_lt_succ hi)⟩

/-- Joint measurability through all steps. -/
theorem iterate_meas (h : Kernels z δ e C m ψ κ) (hk : ContDiff ℝ 1 κ)
    (hf : ∀ n, Measurable (χ n)) (hb : ∀ n, Measurable (b n)) (n : ℕ) :
    Measurable (Function.uncurry (iterate χ b δ z a m κ n)) := by
  induction n with
  | zero => exact seed_meas h hk
  | succ n ih =>
    exact (((hf n).comp measurable_fst).mul ih).sub
      (((hb n).comp measurable_fst).mul (h.clock.meas.comp measurable_snd))

end Flows.Billiards3D.Front.Rotation.Transport
