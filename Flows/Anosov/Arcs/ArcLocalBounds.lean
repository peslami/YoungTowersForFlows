module

public import Flows.Anosov.Arcs.ArcBox

/-! # Hölder estimates on the parameter domain -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
variable {X : Type} [MetricSpace X] {D : Set X} {f g : X → ℝ} {β α K L c : ℝ}

/-- Uniform and local Hölder bound.
The same number bounds the function and its changes on distances at most one. -/
structure Bound (D : Set X) (β K : ℝ) (f : X → ℝ) : Prop where
  nonneg : 0 ≤ K
  size : ∀ x ∈ D, |f x| ≤ K
  local_bound : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ 1 → |f x - f y| ≤ K * dist x y ^ β

namespace Bound

/-- Pass to a smaller exponent after a nonexpanding map. -/
theorem pull {Y : Type} [MetricSpace Y] {w : Y → ℝ} (h : HolderControl w α K)
    (hβ : 0 < β) (ha : β ≤ α) (p : X → Y)
    (hp : ∀ x ∈ D, ∀ y ∈ D, dist (p x) (p y) ≤ dist x y) :
    Bound D β K (w ∘ p) := by
  refine ⟨h.nonneg,fun x _ => by simpa using h.bound (p x),?_⟩
  intro x hx y hy hd
  have hw := h.variation (p x) (p y)
  have h₁ := Real.rpow_le_rpow dist_nonneg (hp x hx y hy) (hβ.le.trans ha)
  have h₂ := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd hβ.le ha
  rw [Real.norm_eq_abs] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left (h₁.trans h₂) h.nonneg)

theorem mul (hf : Bound D β K f) (hg : Bound D β L g) :
    Bound D β (2*K*L) (fun x => f x * g x) := by
  have hK := hf.nonneg
  have hL := hg.nonneg
  refine ⟨by positivity,?_,?_⟩
  · intro x hx
    rw [abs_mul]
    exact (mul_le_mul (hf.size x hx) (hg.size x hx) (abs_nonneg _) hK).trans
      (mul_le_mul_of_nonneg_right (by linarith) hL)
  intro x hx y hy hd
  rw [show f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (hf.local_bound x hx y hy hd) (hg.size x hx)
    (abs_nonneg _) (by positivity)) (mul_le_mul (hf.size y hy) (hg.local_bound x hx y hy hd)
      (abs_nonneg _) hK)).trans_eq ?_
  ring

theorem reciprocal (hf : Bound D β K f) (hc : 0 < c) (h : ∀ x ∈ D, c ≤ f x) :
    Bound D β (c⁻¹+K/(c*c)) (fun x => (f x)⁻¹) := by
  have hK := hf.nonneg
  refine ⟨by positivity,?_,?_⟩
  · intro x hx
    rw [abs_inv,abs_of_pos (hc.trans_le (h x hx))]
    exact (inv_anti₀ hc (h x hx)).trans (le_add_of_nonneg_right (by positivity))
  intro x hx y hy hd
  have hx' := hc.trans_le (h x hx)
  have hy' := hc.trans_le (h y hy)
  rw [inv_sub_inv hx'.ne' hy'.ne',abs_div,abs_of_pos (mul_pos hx' hy'),abs_sub_comm]
  refine (div_le_div₀ (by positivity) (hf.local_bound x hx y hy hd) (by positivity)
    (mul_le_mul (h x hx) (h y hy) hc.le hx'.le)).trans ?_
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- All parameter distances. -/
theorem global_bound (hf : Bound D β K f) (hb : 0 < β) (x) (hx : x ∈ D) (y) (hy : y ∈ D) :
    |f x - f y| ≤ 2*K * dist x y ^ β := by
  have hk := hf.nonneg
  rcases le_total (dist x y) 1 with h|h
  · exact (hf.local_bound x hx y hy h).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  exact (abs_sub _ _).trans ((add_le_add (hf.size x hx) (hf.size y hy)).trans
    ((two_mul K).symm.le.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow h hb.le))))

end Bound
end Flows.Anosov.Arcs
