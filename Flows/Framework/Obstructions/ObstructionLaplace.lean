module

public import Flows.Framework.Obstructions.ObstructionCutoffEntire
public import ErgodicTheory.Suspension.ReturnCount
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Nonnegative elapsed times with a given number of completed returns -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Tower
variable {P : Type*} [MeasurableSpace P] (D : Suspension P)
    {χ : ℝ → ℝ} {z : ℂ} {F G : P → ℂ}

/-- One-sided Laplace transform.
The time parameter includes the starting instant. -/
def laplace (z : ℂ) (h : ℝ → ℂ) : ℂ :=
  ∫ t in Ici (0 : ℝ), Complex.exp (-z*t) * h t

/-- Height test on a suspension.
The phase is evaluated on the section. -/
def test (χ : ℝ → ℝ) (F : P → ℂ) (w : P × ℝ) : ℂ := F w.1 * χ w.2

omit [MeasurableSpace P] in
/-- Uniform bound for a test. -/
theorem test_bound {c : ℝ} (h : Cutoff χ c) (hf : ∀ p, ‖F p‖ ≤ 1) (w : P × ℝ) :
    ‖test χ F w‖ ≤ 1 := by
  rw [test,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg _)]
  exact (mul_le_of_le_one_left (h.nonneg _) (hf _)).trans (h.le_one _)

/-- Measurable test. -/
theorem measurable_test {c : ℝ} (h : Cutoff χ c) (hf : Measurable F) :
    Measurable (test χ F) :=
  (hf.comp measurable_fst).mul (Complex.continuous_ofReal.measurable.comp (h.smooth.continuous.measurable.comp measurable_snd))

/-- Integrand along an orbit.
Keep both tests in the product to preserve the restriction on the initial height. -/
def flight (χ : ℝ → ℝ) (F G : P → ℂ) (z : ℂ) (w : P × ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-z*t) * (test χ F w * test χ G (D.flow.act t w))

/-- Pointwise majorant for the time integral. -/
theorem flight_bound (h : Cutoff χ D.c) (hf : ∀ p, ‖F p‖ ≤ 1) (hg : ∀ p, ‖G p‖ ≤ 1)
    (z : ℂ) (w : P × ℝ) (t : ℝ) :
    ‖flight D χ F G z w t‖ ≤ ‖Complex.exp (-z*t)‖ := by
  rw [flight,norm_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (test_bound h hf _)).trans (test_bound h hg _))

/-- Absolute convergence in time at each starting point. -/
theorem integrable_flight (h : Cutoff χ D.c) (hf : ∀ p, ‖F p‖ ≤ 1) (hG : Measurable G)
    (hg : ∀ p, ‖G p‖ ≤ 1) (hz : 0 < z.re) (w : P × ℝ) :
    IntegrableOn (flight D χ F G z w) (Ici 0) := by
  have hi := Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (integrableOn_exp_mul_complex_Ioi (show (-z).re < 0 by simpa) 0)
  refine Integrable.mono hi ?_ (.of_forall (flight_bound D h hf hg z w))
  have hm : Measurable (fun t => D.flow.act t w) :=
    D.flow.measurable.comp (measurable_id.prodMk measurable_const)
  exact (Measurable.mul (by fun_prop) (measurable_const.mul
    ((measurable_test h hG).comp hm))).aestronglyMeasurable

/-- Times with fixed return count. -/
def countSet (p : P) (s : ℝ) (n : ℕ) : Set ℝ :=
  {t | 0 ≤ t ∧ D.count p (s+t) = n}

/-- Measurability of a count set. -/
theorem countSet_measurable (p : P) (s : ℝ) (n : ℕ) :
    MeasurableSet (countSet D p s n) := by
  have hm : Measurable (fun t => D.count p (s+t)) :=
    D.measurable_count.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  exact measurableSet_Ici.inter (hm (measurableSet_singleton n))

/-- Identification by the terminal height.
The lower endpoint belongs to the new flight. -/
theorem countSet_mem {p : P} {s t : ℝ} {n : ℕ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : s+t - elapsed D.R D.r n p ∈ Ico 0 D.c) :
    t ∈ countSet D p s n := by
  have hst := add_nonneg hs ht
  refine ⟨ht,le_antisymm (Nat.lt_succ_iff.mp ?_) ((D.le_count p hst n).mpr
    (sub_nonneg.mp hu.1))⟩
  rw [← not_le,D.le_count p hst,D.elapsed_next]
  linarith [hu.2,D.lower (D.R^[n] p)]

/-- Sum over completed returns.
Integrability on the half-line permits summation over the disjoint count sets. -/
theorem countSet_sum (p : P) (s : ℝ) {f : ℝ → ℂ} (hi : IntegrableOn f (Ici 0)) :
    HasSum (fun n => ∫ t in countSet D p s n, f t) (∫ t in Ici (0 : ℝ), f t) := by
  have he : (⋃ n, countSet D p s n) = Ici 0 := by
    ext t
    simp [countSet]
  rw [← he] at hi ⊢
  refine hasSum_integral_iUnion (countSet_measurable D p s) ?_ hi
  intro i j hij
  exact disjoint_left.mpr fun t h₁ h₂ => hij (h₁.2.symm.trans h₂.2)

end
end Flows.Framework.YoungStructure.Obstruction
