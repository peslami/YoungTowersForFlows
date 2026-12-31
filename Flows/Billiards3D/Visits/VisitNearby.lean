import Flows.Billiards3D.Visits.VisitWindow
import Flows.Billiards3D.Visits.VisitExceptional

/-! # VisitNearby -/

open Billiard3D MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {C L lam β : ℝ}

/-- The exponent and word fraction for the metric test
precede the choice of the central cylinder. Only the first state
must lie outside the exceptional set. -/
theorem AngleBounds.nearby (h : AngleBounds T L) (hT : T.FiniteHorizon)
    (hl : 0 < L) (hp : PairRates T C lam) (hβ : 0 < β) (hb : β < lam/2) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      ∃ E : Set (Phase T), MeasurableSet E ∧
        flat (periodic hT) E ≤ ENNReal.ofReal (3 * exp (-γ*n)) ∧
        ∀ x y : regular (periodic hT), x.val ∉ E → dist x.val y.val ≤ exp (-(n:ℝ)) →
          Agree (orbit (periodic hT) x) (orbit (periodic hT) y) {i | |(i:ℝ)| ≤ c*n} := by
  obtain ⟨c,hc,hw⟩ := Orbit.window hT hβ (show 0 < L * exp 1 by positivity)
  let a := min (β/2) 1
  have ha : 0 < a := lt_min (half_pos hβ) one_pos
  have ht : Tendsto (fun n : ℕ => c*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hf : Tendsto (fun n : ℕ => ⌊c*(n:ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ht
  refine ⟨c,a*c/2,hc,by positivity,?_⟩
  filter_upwards [hw,hf.eventually (h.exceptional hT hl hp hβ hb),
    ht.eventually (eventually_ge_atTop 2)] with n hn he hs
  obtain ⟨E,hm,hu,hg⟩ := he
  refine ⟨E,hm,hu.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    have hi : c*(n:ℝ) ≤ 2*(⌊c*(n:ℝ)⌋₊:ℝ) := by
      linarith only [hs,Nat.lt_floor_add_one (c*(n:ℝ))]
    change -a * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left hi ha.le]
  intro x y hx hy
  obtain ⟨h₁,h₂,h₃⟩ := hg (orbit (periodic hT) x) (by rwa [orbit_zero])
  exact hn _ _ _ h₁ h₂ h₃ (by rwa [orbit_zero,orbit_zero])

end Flows.Billiards3D.Section
