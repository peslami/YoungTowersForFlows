module

public import Flows.Framework.Criteria.Criterion
public import ErgodicTheory.NaturalExtension.RelativeScale

/-! # A finite common past

We follow two futures through the same inverse branches, in the order
specified by the past. The stable maps act in the opposite order.
For (F6)(b) we use only the pairs obtained from the original two futures.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace Flows.Framework

variable {X Y ι : Type*}

variable {B : BranchData X Y ι} {lam ζ K : ℝ}

section
variable [MetricSpace X] [MetricSpace Y]

/-- Iterated self-similarity. A common prefix of the two
pasts can be moved from the stable coordinates to the two futures. -/
theorem StripEstimates.word (h : StripEstimates B lam ζ K)
    (w : List ι) (x x' : X) (y v : Y) :
    displacement B.shift x x' (B.prefix w y) (B.prefix w v) =
      displacement B.shift (B.back w x) (B.back w x') y v := by
  induction w generalizing x x' with
  | nil => rfl
  | cons i w ih =>
    change displacement _ _ _ (B.stable i (B.prefix w y)) (B.stable i (B.prefix w v)) = _
    rw [← selfsimilar B.shift (B.inverse i) (B.stable i) B.timeS (B.timeU i) (h.time i)]
    exact ih _ _

/-- Geometric bound. At a common prefix of length n,
the two differences in the future coordinate each cost a factor
\`(lam ^ (ζ / 2)) ^ (2 * n)\`. -/
theorem StripEstimates.geometric (h : StripEstimates B lam ζ K) (hK : 0 ≤ K)
    (hd : ∀ x x' : X, dist x x' ≤ 1)
    (hf : ∀ i x x', dist (B.inverse i x) (B.inverse i x') ≤ lam * dist x x')
    (w : List ι) (x x' : X) (y v : Y) :
    |displacement B.shift x x' (B.prefix w y) (B.prefix w v)| ≤
      2 * K * ((lam ^ (ζ / 2)) ^ w.length)^2 := by
  rw [h.word]
  have he : (lam ^ w.length) ^ ζ = ((lam ^ (ζ / 2)) ^ w.length)^2 := by
    rw [← pow_rpow_swap h.positive.le, ← Real.rpow_mul_natCast (pow_nonneg h.positive.le _)]
    norm_num
  have ht (u : Y) : |B.shift (B.back w x') u - B.shift (B.back w x) u| ≤
      K * (lam ^ w.length) ^ ζ :=
    (h.regular _ _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (BranchData.back_dist h.positive.le hd hf w x' x)
        h.exponent.le) hK)
  unfold displacement
  rw [show ∀ a b c : ℝ, a - b + c = a - (b - c) by intros; ring, ← he]
  exact (abs_sub _ _).trans ((add_le_add (ht v) (ht y)).trans_eq (by ring))

end

/-- Change of reference past. An estimate relative to one
past suffices for the displacement between any two pasts. -/
theorem displacement_anchor (s : X → Y → ℝ) (x x' : X) (u y v : Y) :
    |displacement s x x' y v| ≤ |displacement s x x' u v| + |displacement s x x' u y| := by
  have eq : displacement s x x' y v =
      displacement s x x' u v - displacement s x x' u y := by
    unfold displacement
    ring
  rw [eq]
  exact abs_sub _ _

end Flows.Framework
