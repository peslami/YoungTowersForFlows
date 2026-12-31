module

public import Flows.Framework.ReturnMaps.RoofVariation

/-! # Convergence of both alignment series

The backward series starts one step earlier and reverses the two
terms. Its estimate retains the gain from a common future word.
-/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower Past
variable {S X ι M : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace MapSection
variable {D : MapSection P X ι} {C α : ℝ}

/-- Summable geometric bound. The same majorant
gives absolute convergence and an explicit bound on the sum. -/
theorem geometric_sum {u : ℕ → ℝ} {L : ℝ} (ha : 0 ≤ α) (hs : α < 1)
    (hu : ∀ j, |u j| ≤ L * α ^ j) :
    Summable u ∧ |∑' j, u j| ≤ L * (1-α)⁻¹ := by
  have hb := (summable_geometric_of_lt_one ha hs).mul_left L
  have hn : ∀ j, ‖u j‖ ≤ L * α ^ j := fun j => by rw [Real.norm_eq_abs]; exact hu j
  have hm := Summable.of_norm_bounded hb hn
  refine ⟨hm,?_⟩
  rw [← Real.norm_eq_abs,← tsum_geometric_of_lt_one ha hs,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hm.norm).trans (hm.norm.tsum_le_tsum hn hb)

namespace Variation
variable (h : Variation D C α)
include h

/-- Stable series. The bound is uniform over the
future and the two past coordinates. -/
theorem stable_sum (x : X) (y v : ℕ → ι) :
    Summable (roofDiff P.f P.τ (D.point (x,y)) (D.point (x,v))) ∧
    |roofSum P.f P.τ (D.point (x,y)) (D.point (x,v))| ≤ C * (1-α)⁻¹ :=
  geometric_sum h.positive.le h.strict (h.stable x y v)

/-- Unstable series. Each additional common
return gains at least one power of the contraction factor. -/
theorem unstable_sum {x z : X} {N : ℕ} (hx : D.common x z N) (y : ℕ → ι) :
    Summable (roofDiff D.prev P.τ (D.prev (D.point (z,y))) (D.prev (D.point (x,y)))) ∧
    |roofSum D.prev P.τ (D.prev (D.point (z,y))) (D.prev (D.point (x,y)))| ≤
      C * α ^ N * (1-α)⁻¹ := by
  apply geometric_sum h.positive.le h.strict
  intro j
  refine (h.backward hx y (j+1) (Nat.succ_pos _)).trans ?_
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h.positive.le h.strict.le
    (Nat.add_le_add (D.steps_lower N x) (Nat.le_succ j))) h.constant

/-- Unrestricted unstable bound. Two arbitrary
futures agree through zero returns. -/
theorem past_sum (x z : X) (y : ℕ → ι) :
    Summable (roofDiff D.prev P.τ (D.prev (D.point (z,y))) (D.prev (D.point (x,y)))) ∧
    |roofSum D.prev P.τ (D.prev (D.point (z,y))) (D.prev (D.point (x,y)))| ≤
      C * (1-α)⁻¹ := by
  simpa using h.unstable_sum (show D.common x z 0 from fun j hj => (Nat.not_lt_zero _ hj).elim) y

end Variation
end MapSection
end Flows.Framework
