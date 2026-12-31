import Flows.Billiards3D.Rectangles.SmallDepth

/-! # SmallRates -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {K C D γ a κ e : ℝ}

/-- At both integer depths the exponential error
is bounded by a power of the side length, with a strict margin
in the exponent. -/
theorem depth_error {c L : ℝ} {j : ℝ → ℕ}
    (hγ : 0 < γ) (ha : a < γ*c/2)
    (hj : ∀ e : ℝ, c*(-log e/2) - L ≤ (j e:ℝ)) (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, D * exp (-γ*j e) ≤ e^a := by
  filter_upwards [self_mem_nhdsWithin,absorb (D * exp (γ*L)) ha] with e he h
  have hp : 0 < e := he
  refine le_trans ?_ h
  rw [mul_assoc,rpow_def_of_pos hp,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hD
  rw [exp_le_exp]
  have hv := mul_le_mul_of_nonneg_left (hj e) hγ.le
  linarith only [hv]

/-- First error. -/
theorem first_error (hγ : 0 < γ) (ha : a < γ/2) (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, D * exp (-γ*depth e) ≤ e^a := by
  apply depth_error (c := 1) (L := 1) hγ (by simpa using ha) ?_ D hD
  intro e
  unfold depth
  linarith only [Nat.lt_floor_add_one (-log e / 2)]

/-- Second error. -/
theorem second_error {c : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (ha : a < γ*c/2) (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, D * exp (-γ*shorter c e) ≤ e^a := by
  apply depth_error (L := c+1) hγ ha ?_ D hD
  intro e
  have h₁ : -log e / 2 < (depth e:ℝ)+1 := Nat.lt_floor_add_one _
  have h₂ : c*depth e < (shorter c e:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [mul_lt_mul_of_pos_left h₁ hc,h₂]

end Flows.Billiards3D.Section.Block
