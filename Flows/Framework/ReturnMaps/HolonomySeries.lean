module

public import Flows.Framework.ReturnMaps.QuotientJacobian

/-! # The logarithmic stable holonomy series

Use partial sums in section steps. A bound on the remainder
suffices to identify shifted series by uniqueness of the limit.
-/

@[expose] public section
open MeasureTheory Set Function Filter Topology
namespace Flows.Framework.PlaqueJacobian
open Tower
variable {S X Y ι : Type*} {F : X → X} {A : ι → Set X} {e : ι → Y → Y}
    {f : S → S} {p : X × Y → S} {l : ι → ℕ} {φ : S → ℝ}
    {H : Y → Y → X → ℝ} {K β : ℝ}

/-- Finite logarithmic ratio. The first
point supplies the denominator of the ratio of forward Jacobians. -/
def ratioSum (f : S → S) (φ : S → ℝ) (a b : S) (m : ℕ) :=
  elapsed f φ m b - elapsed f φ m a

/-- Splitting the ratio. Remove the first k
terms before restarting at the two image points. -/
theorem ratio_add (a b : S) (k m : ℕ) :
    ratioSum f φ a b (k+m) =
      ratioSum f φ a b k + ratioSum f φ (f^[k] a) (f^[k] b) m := by
  induction k generalizing a b with
  | zero => simp [ratioSum,elapsed]
  | succ k ih =>
    rw [Nat.succ_add,iterate_succ_apply,iterate_succ_apply]
    unfold ratioSum at *
    simp only [elapsed]
    linarith only [ih (f a) (f b)]

/-- Convergence of the ratios. An exponential
remainder estimate identifies the logarithmic density. -/
theorem ratio_limit {a b : S} {r : ℝ} (hb : 0 < β) (hs : β < 1)
    (hr : ∀ m, |r - ratioSum f φ a b m| ≤ K * β ^ m) :
    Tendsto (ratioSum f φ a b) atTop (𝓝 r) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hs).const_mul K)
    (fun _ => dist_nonneg) (fun m => ?_)
  rw [Real.dist_eq,abs_sub_comm]
  exact hr m

/-- Holonomy at an image pair. The logarithmic
density at the image is the remainder of the original series. -/
theorem ratio_tail {a b : S} {r t : ℝ} {k : ℕ} (hb : 0 < β) (hs : β < 1)
    (hr : ∀ m, |r - ratioSum f φ a b m| ≤ K * β ^ m)
    (ht : ∀ m, |t - ratioSum f φ (f^[k] a) (f^[k] b) m| ≤ K * β ^ m) :
    r = ratioSum f φ a b k + t := by
  refine tendsto_nhds_unique_of_eventuallyEq
    ((ratio_limit hb hs hr).comp (tendsto_add_atTop_nat k))
    (tendsto_const_nhds.add (ratio_limit hb hs ht)) ?_
  exact Eventually.of_forall fun m => by
    simp only [comp_apply,add_comm m k,ratio_add]

end Flows.Framework.PlaqueJacobian
