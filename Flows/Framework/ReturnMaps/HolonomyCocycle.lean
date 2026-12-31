module

public import Flows.Framework.ReturnMaps.ReturnJacobian

/-! # From the stable holonomy series to a return cocycle -/

@[expose] public section
open MeasureTheory Set Function Filter Topology
namespace Flows.Framework.PlaqueJacobian
open Tower
variable {S X Y ι : Type*} {F : X → X} {A : ι → Set X} {e : ι → Y → Y}
    {f : S → S} {p : X × Y → S} {l : ι → ℕ} {φ : S → ℝ}
    {H : Y → Y → X → ℝ} {K β : ℝ}
variable (hl : ∀ i, 0 < l i)
    (hit : ∀ i x, x ∈ A i → ∀ y, f^[l i] (p (x,y)) = p (F x,e i y))
    (hK : 0 ≤ K) (hb : 0 < β) (hs : β < 1)
    (hr : ∀ (x : futures F A) y v m,
      |H y v x.val - ratioSum f φ (p (x.val,y)) (p (x.val,v)) m| ≤ K * β ^ m)
include hit hb hs hr

/-- Residual at a return. The logarithmic
holonomy at the two images equals the original logarithmic
holonomy less the finite ratio accumulated on the way. -/
theorem residual (x : futures F A) (y v : Y) (j : ℕ) :
    H y v x.val = ratioSum f φ (p (x.val,y)) (p (x.val,v)) (countSteps l x j) +
      H (along e x y j) (along e x v j) (futures.shift^[j] x).val := by
  apply ratio_tail hb hs (hr x y v)
  rw [endpoints hit,endpoints hit]
  exact hr _ _ _

include hl hK

/-- Cocycle from return estimates. The stable
remainder estimate in section steps also holds in returns.
The unstable estimate here is already for a full return. -/
theorem of_series {L : ℝ}
    (hu : ∀ (x z : futures F A) n, 0 < n →
      (∀ j < n, futures.label (futures.shift^[j] x) = futures.label (futures.shift^[j] z)) →
      ∀ y, |returnLog f p φ l (futures.label x) x.val y -
        returnLog f p φ l (futures.label z) z.val y| ≤ L * β ^ n) :
    Cocycle F A e (returnLog f p φ l) H (max K L) β where
  constant := hK.trans (le_max_left _ _)
  positive := hb
  strict := hs
  step x y v := by
    have he := residual hit hb hs hr x y v 1
    simp only [countSteps,zero_add,iterate_zero_apply,iterate_one,along,ratioSum] at he
    exact sub_eq_of_eq_add (show H y v x.val = _ + _ from he)
  stable x y v j := by
    have hj : j ≤ countSteps l x j := by
      cases j with
      | zero => exact le_rfl
      | succ j => exact (show j+1 ≤ l (futures.label x) + j by
          have := hl (futures.label x)
          omega).trans (steps_after hl x j)
    have h := hr x y v (countSteps l x j)
    rw [residual hit hb hs hr x y v j,add_sub_cancel_left] at h
    exact h.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_of_le_one hb.le hs.le hj)
      (by positivity) (hK.trans (le_max_left _ _)))
  unstable x z n hn h y := (hu x z n hn h y).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Cocycle from section estimates. A backward
geometric bound on one-step logarithmic differences up to the
first return supplies the full return estimate. -/
theorem of_steps {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ (x z : futures F A) n, 0 < n →
      (∀ j < n, futures.label (futures.shift^[j] x) = futures.label (futures.shift^[j] z)) →
      ∀ y j, j < l (futures.label x) →
        |φ (f^[j] (p (x.val,y))) - φ (f^[j] (p (z.val,y)))| ≤
          L * β ^ (countSteps l x n - j)) :
    Cocycle F A e (returnLog f p φ l) H (max K (L * (1-β)⁻¹)) β := by
  apply of_series hl hit hK hb hs hr
  intro x z n hn h y
  have he : futures.label x = futures.label z := h 0 hn
  unfold returnLog
  rw [← he]
  apply return_bound hL hb hs _ (hu x z n hn h y)
  cases n with
  | zero => omega
  | succ n => exact Nat.succ_le_succ (steps_after hl x n)

end Flows.Framework.PlaqueJacobian
