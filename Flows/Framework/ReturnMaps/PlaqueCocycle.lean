module

public import Flows.Framework.ReturnMaps.HolonomyVariation

/-! # A comparison of holonomies along consecutive returns -/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}  {B : BranchData X Y ι}
    {F : X → X} {A : ι → Set X}
namespace PlaqueJacobian
variable {e : ι → Y → Y} {J : ι → X → Y → ℝ} {H : Y → Y → X → ℝ} {K β : ℝ}

/-- Successive stable coordinates. Follow
the departures of a fixed future in chronological order. -/
noncomputable def along (e : ι → Y → Y) (x : futures F A) (y : Y) : ℕ → Y
  | 0 => y
  | j+1 => e (futures.label (futures.shift^[j] x)) (along e x y j)

/-- Logarithmic plaque estimates. The density
H y v is the logarithm of plaque measure at y relative to that at
v in the common future coordinate. The forward log Jacobian J
uses departure coordinates. The stable bound is required only
after following a common future. -/
structure Cocycle (F : X → X) (A : ι → Set X) (e : ι → Y → Y)
    (J : ι → X → Y → ℝ) (H : Y → Y → X → ℝ) (K β : ℝ) : Prop where
  constant : 0 ≤ K
  positive : 0 < β
  strict : β < 1
  step : ∀ (x : futures F A) y v,
    H y v x.val - H (e (futures.label x) y) (e (futures.label x) v) (F x.val) =
      J (futures.label x) x.val v - J (futures.label x) x.val y
  stable : ∀ (x : futures F A) y v j,
    |H (along e x y j) (along e x v j) (futures.shift^[j] x).val| ≤ K * β ^ j
  unstable : ∀ (x z : futures F A) n, 0 < n →
    (∀ j < n, futures.label (futures.shift^[j] x) = futures.label (futures.shift^[j] z)) →
    ∀ y, |J (futures.label x) x.val y - J (futures.label z) z.val y| ≤ K * β ^ n

/-- Identical plaque coordinates. Equal starting
coordinates evolve identically up to the first differing strip. -/
theorem along_eq {x z : futures F A} {n : ℕ}
    (h : ∀ j < n, futures.label (futures.shift^[j] x) = futures.label (futures.shift^[j] z))
    (y : Y) {k : ℕ} (hk : k ≤ n) : along e x y k = along e z y k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [along,along,h k hk,ih (by omega)]

namespace Cocycle
variable (d : Cocycle F A e J H K β)
include d

/-- Holonomy on a common cylinder. Compare
the two forward Jacobians separately on their unstable plaques. -/
theorem variation {x z : futures F A} {n : ℕ}
    (h : ∀ j < n, futures.label (futures.shift^[j] x) = futures.label (futures.shift^[j] z))
    (y v : Y) :
    |H y v x.val - H y v z.val| ≤ 2 * (4*K) * (1-β)⁻¹ * Real.sqrt β ^ n := by
  let L (a : futures F A) (b : Y) (j : ℕ) :=
    J (futures.label (futures.shift^[j] a)) (futures.shift^[j] a).val (along e a b j)
  have hor (b : Y) (j : ℕ) (hj : j < n) : |L x b j - L z b j| ≤ K * β ^ (n-j) := by
    unfold L
    rw [along_eq h b hj.le]
    apply d.unstable _ _ _ (by omega)
    intro k hk
    rw [← iterate_add_apply,← iterate_add_apply]
    exact h _ (by omega)
  have step (a : futures F A) (j : ℕ) (_ : j < n) :
      H (along e a y j) (along e a v j) (futures.shift^[j] a).val -
      H (along e a y (j+1)) (along e a v (j+1)) (futures.shift^[j+1] a).val =
        L a v j - L a y j := by
    rw [iterate_succ_apply']
    exact d.step _ _ _
  exact holonomy_bound d.constant d.positive d.strict (d.stable x y v) (d.stable z y v)
    (step x) (step z) (hor v) (hor y)

end Cocycle
end PlaqueJacobian
end Flows.Framework
