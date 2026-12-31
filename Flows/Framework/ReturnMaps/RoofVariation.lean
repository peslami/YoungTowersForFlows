module

public import Flows.Framework.ReturnMaps.MapSection

/-! # Variation of the section roof into the past

To compare the roof before the current point, extend the common
cylinder by the most recent past symbol. Repeat until the point
of evaluation lies in the extended cylinder.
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

/-- Roof estimates on plaques. The stable
estimate holds at every future step. The unstable estimate is
required only up to the last departure of a nonempty cylinder. -/
structure Variation (D : MapSection P X ι) (C α : ℝ) : Prop where
  constant : 0 ≤ C
  positive : 0 < α
  strict : α < 1
  stable : ∀ x y v j, |roofDiff P.f P.τ (D.point (x,y)) (D.point (x,v)) j| ≤ C * α ^ j
  unstable : ∀ x z y N, 0 < N → D.common x z N → ∀ j < D.steps N x,
    |roofDiff P.f P.τ (D.point (x,y)) (D.point (z,y)) j| ≤ C * α ^ (D.steps N x - j)

variable (h : Variation D C α)

/-- Steps before a hit. A backward iterate through
at most one return is the complementary forward iterate. -/
theorem before_hit (D : MapSection P X ι) (x : X) (y : ℕ → ι)
    {j : ℕ} (hj : j ≤ D.length (y 0)) :
    D.prev^[j] (D.point (x,y)) =
      P.f^[D.length (y 0) - j] (D.point (D.pre (y 0) x,tail y)) := by
  have he := D.earlier x y
  rw [← Nat.add_sub_of_le hj,iterate_add_apply] at he
  rw [← he]
  exact D.inverse.iterate j _

include h
/-- Backward roof variation. The exponent includes
all common future steps and the distance into the past. The common
future cylinder may have length zero. -/
theorem Variation.backward {x z : X} {N : ℕ} (hx : D.common x z N) (y : ℕ → ι)
    (j : ℕ) (hj : 0 < j) :
    |P.τ (D.prev^[j] (D.point (x,y))) - P.τ (D.prev^[j] (D.point (z,y)))| ≤
      C * α ^ (D.steps N x + j) := by
  induction j using Nat.strong_induction_on generalizing x z N y with
  | ind j ih =>
    let i := y 0
    have hi := D.positive i
    have he := D.common_pre hx i
    have hs : D.steps (N+1) (D.pre i x) = D.length i + D.steps N x := by
      rw [steps,D.inside,D.right]
    by_cases hj' : j ≤ D.length i
    · have hb := h.unstable _ _ (tail y) _ (Nat.succ_pos _) he (D.length i-j)
        (by rw [hs]; omega)
      rw [hs,show D.length i + D.steps N x - (D.length i-j) = D.steps N x+j by omega] at hb
      rw [D.before_hit x y hj',D.before_hit z y hj',abs_sub_comm]
      exact hb
    · have hb := ih (j-D.length i) (by omega) he (tail y) (by omega)
      rw [hs,show D.length i + D.steps N x + (j-D.length i) = D.steps N x+j by omega] at hb
      have hw (a : X) : D.prev^[j] (D.point (a,y)) =
          D.prev^[j-D.length i] (D.point (D.pre i a,tail y)) := by
        have ha : D.prev^[D.length i] (D.point (a,y)) = D.point (D.pre i a,tail y) := by
          rw [← D.earlier a y]
          exact D.inverse.iterate _ _
        rw [← ha,← iterate_add_apply,Nat.sub_add_cancel (by omega)]
      rw [hw x,hw z]
      exact hb

end MapSection
end Flows.Framework
