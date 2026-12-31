import Flows.Billiards3D.Visits.VisitFinite
import Flows.Billiards3D.Visits.VisitNearby

/-! # VisitUnion -/

open Billiard3D MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {C L lam β c γ : ℝ} {n₀ N : ℕ} {z : Orbit T}

/-- The two exceptional-set assertions in Q5
at a fixed scale, with a common measurable exceptional set. -/
def Block.test (d : Block (periodic hT)) (c : ℝ) (n : ℕ) (r : ℝ) : Prop :=
  ∃ E : Set (Phase T), MeasurableSet E ∧ flat (periodic hT) E ≤ ENNReal.ofReal r ∧
    (∀ x y : regular (periodic hT), x.val ∉ E → y.val ∉ E →
      Agree (orbit (periodic hT) x) (orbit (periodic hT) y) (Icc (-(n:ℤ)) n) →
        (x.val ∈ d.Q ↔ y.val ∈ d.Q)) ∧
    ∀ x y : regular (periodic hT), x.val ∉ E → dist x.val y.val ≤ exp (-(n:ℝ)) →
      Agree (orbit (periodic hT) x) (orbit (periodic hT) y) {i | |(i:ℝ)| ≤ c*n}

/-- Choose the rate before the cylinder. The entry scale
can depend on the cylinder. -/
theorem AngleBounds.tests (h : AngleBounds T L) (hT : T.FiniteHorizon)
    (hl : 0 < L) (hp : PairRates T C lam) (hβ : 0 < β) (hb : β < lam/2) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ γ ≤ lam ∧
      ∀ {z : Orbit T} {n₀ N : ℕ} (d : Coded (periodic hT) z β n₀ N C lam),
      ∀ᶠ n : ℕ in atTop, d.block.test c n (4*exp (-γ*n)) := by
  obtain ⟨a,b,ha,hb',hx⟩ := h.nearby hT hl hp hβ hb
  let γ := min lam (min (β/40) b)
  have hg : 0 < γ := lt_min hp.positive (lt_min (by positivity) hb')
  refine ⟨a,γ,ha,hg,min_le_left _ _,?_⟩
  intro z n₀ N d
  filter_upwards [hx,d.membership hβ hb] with n hn hm
  obtain ⟨U,hu,ht,he⟩ := hn
  obtain ⟨V,hv,hs,hv'⟩ := hm
  refine ⟨U ∪ V,hu.union hv,?_,fun x y h₁ h₂ =>
    hv' x y (fun h => h₁ (.inr h)) (fun h => h₂ (.inr h)),
    fun x y h₁ => he x y (fun h => h₁ (.inl h))⟩
  refine (measure_union_le _ _).trans ((add_le_add ht hs).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have lr (a : ℝ) (h : γ ≤ a) : exp (-a*n) ≤ exp (-γ*n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))
  have hg' : γ ≤ min (β/40) b := min_le_right _ _
  linarith only [lr _ (hg'.trans (min_le_left _ _)),lr _ (hg'.trans (min_le_right _ _))]

end Flows.Billiards3D.Section
