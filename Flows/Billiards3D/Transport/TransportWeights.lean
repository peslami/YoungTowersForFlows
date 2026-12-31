import Flows.Billiards3D.Transport.PartsScale
import Mathlib.Algebra.Order.Field.GeomSum

/-! # Signed corrections transported with a common label -/

open Billiard3D MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

namespace Transport
variable {U : Type} [MeasurableSpace U] {μ : Measure U}
  {r q θ A B C : ℝ} {χ : ℕ → U → ℝ} {d z : ℕ → U → ℝ → ℝ}

/-- Integrated absolute weight at a fixed label.
The label may distinguish the two endpoints and an intermediate
tilt. It includes the initial foot. The clock variable is integrated
separately because the cutoff is constant in that variable. -/
def size (f : ℝ → ℝ) := ∫ s, |f s|

/-- Recurrence of the weights on initial labels.
The label measure need not be normalized. The parameters r, q
and θ describe the scale ratio, correction decay and cutoff decay. -/
structure Evolution (μ : Measure U) (χ : ℕ → U → ℝ) (d z : ℕ → U → ℝ → ℝ)
    (r q θ A B C : ℝ) : Prop where
  scale : 0 ≤ r
  ratio : q ∈ Ico (0:ℝ) 1
  cutoff : θ ∈ Ico (0:ℝ) 1
  constants : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C
  range : ∀ k, ∀ᵐ u ∂μ, χ k u ∈ Icc 0 1
  small : ∀ k, MeasurableSet {u | χ k u ≠ 1}
  discarded : ∀ k, μ.real {u | χ k u ≠ 1} ≤ C*r*θ^k
  initial : ∀ᵐ u ∂μ, size (d 0 u) ≤ A
  error : ∀ k, ∀ᵐ u ∂μ, size (z k u) ≤ B*r*q^k
  int : ∀ k, ∀ᵐ u ∂μ, Integrable (d k u) ∧ Integrable (z k u)
  step : ∀ k, ∀ᵐ u ∂μ, ∀ᵐ s, d (k+1) u s = χ k u*d k u s-z k u s

/-- The geometric series at every finite stopping index. -/
theorem geometric (hq : q ∈ Ico (0:ℝ) 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, q^i ≤ (1-q)⁻¹ := by
  simpa only [Nat.Ico_zero_eq_range,pow_zero,one_div] using
    (geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq.1 hq.2)

/-- One step in the clock variable. -/
theorem size_step {f g h : ℝ → ℝ} {c : ℝ} (hc : c ∈ Icc 0 1)
    (hf : Integrable f) (hg : Integrable g) (he : ∀ᵐ s, h s = c*f s-g s) :
    size h ≤ size f+size g := by
  rw [size,size,size,← integral_add hf.abs hg.abs]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hf.abs.add hg.abs) ?_
  filter_upwards [he] with s hs
  rw [hs]
  exact (abs_sub _ _).trans (add_le_add_left (by
    rw [abs_mul,abs_of_nonneg hc.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hc.2) _)

variable (H : Evolution μ χ d z r q θ A B C)
include H

/-- The clock integral stays bounded on the original labels. -/
theorem Evolution.uniform (k : ℕ) :
    ∀ᵐ u ∂μ, size (d k u) ≤ A+B*r*(1-q)⁻¹ := by
  have h : ∀ n : ℕ, ∀ᵐ u ∂μ, size (d n u) ≤ A+B*r*∑ i ∈ Finset.range n, q^i := by
    intro n
    induction n with
    | zero => simpa using H.initial
    | succ n ih =>
      filter_upwards [ih,H.range n,H.int n,H.error n,H.step n] with u hu hc hi hz hs
      rw [Finset.sum_range_succ,mul_add,← add_assoc]
      exact (size_step hc hi.1 hi.2 hs).trans (add_le_add hu hz)
  exact (h k).mono fun _ hu => hu.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (geometric H.ratio k) (mul_nonneg H.constants.2.1 H.scale)) _)

end Transport
end Flows.Billiards3D.Front.Rotation
