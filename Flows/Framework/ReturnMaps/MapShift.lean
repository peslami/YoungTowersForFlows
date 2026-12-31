module

public import Flows.Framework.ReturnMaps.MapOrigins
public import Flows.Framework.ReturnMaps.SplitVariation

/-! # Dependence of the origins on the future

The stable offset is a difference along two distinct pasts.
For its variation in the future one can regroup four roof terms
using either the stable or the unstable plaques.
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
namespace Variation
variable (h : Variation D C α)
include h

/-- Stable offset difference. Hold both past
coordinates fixed while comparing futures in a common cylinder. -/
theorem stable_difference {x z : X} {N : ℕ} (hx : D.common x z N) (y v : ℕ → ι) :
    |roofSum P.f P.τ (D.point (x,v)) (D.point (x,y)) -
      roofSum P.f P.τ (D.point (z,v)) (D.point (z,y))| ≤
      2 * (2*C) * (1-α)⁻¹ * Real.sqrt α ^ N := by
  rw [roofSum,roofSum,← (h.stable_sum x v y).1.tsum_sub (h.stable_sum z v y).1]
  apply split_geometric h.positive h.strict (mul_nonneg (by norm_num) h.constant)
  · intro j
    rw [two_mul,add_mul]
    exact (abs_sub _ _).trans (add_le_add (h.stable x v y j) (h.stable z v y j))
  · intro j hj
    have hs := D.steps_lower N x
    have hu (a : ℕ → ι) :
        |roofDiff P.f P.τ (D.point (x,a)) (D.point (z,a)) j| ≤ C * α ^ (N-j) :=
      (h.unstable x z a N (by omega) hx j (by omega)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h.positive.le h.strict.le
          (Nat.sub_le_sub_right hs j)) h.constant)
    rw [two_mul,add_mul]
    have he := (abs_sub _ _).trans (add_le_add (hu v) (hu y))
    simp only [roofDiff] at he ⊢
    convert he using 2
    ring

variable [Countable ι] [MeasurableSingletonClass ι]

/-- Shift difference. The reference future and
the offset cancel in the unstable difference. The same constant
works for every past and every choice of origins. -/
theorem shift_difference {x z : X} {N : ℕ} (hx : D.common x z N) (y : ℕ → ι)
    (x₀ : X) (y₀ : ℕ → ι) (a : ℝ) :
    |(h.alignment x₀ y₀ a).shift x y - (h.alignment x₀ y₀ a).shift z y| ≤
      5 * C * (1-α)⁻¹ * Real.sqrt α ^ N := by
  let H := h.alignment x₀ y₀ a
  have hu : H.U (x,y) - H.U (z,y) = -H.u y x z := by
    change H.u y x₀ x - a - (H.u y x₀ z - a) = _
    rw [H.unstable_add y x₀ x z]
    ring
  have hs : |H.A (x,y) - H.A (z,y)| ≤ 2 * (2*C) * (1-α)⁻¹ * Real.sqrt α ^ N :=
    h.stable_difference hx y y₀
  have hb : |H.u y x z| ≤ C * α ^ N * (1-α)⁻¹ := (h.unstable_sum hx y).2
  change |(H.A (x,y) - H.U (x,y)) - (H.A (z,y) - H.U (z,y))| ≤ _
  rw [sub_sub_sub_comm,hu,sub_neg_eq_add]
  refine (abs_add_le _ _).trans ((add_le_add hs hb).trans ?_)
  have ha := h.positive
  have hc := h.constant
  have ht := sub_pos.mpr h.strict
  have hw : α ^ N ≤ Real.sqrt α ^ N :=
    pow_le_pow_left₀ ha.le (Real.le_sqrt_of_sq_le (by nlinarith [h.strict])) _
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hc)
    (inv_nonneg.mpr ht.le)
  linarith

end Variation
end MapSection
end Flows.Framework
