import Flows.Billiards3D.Visits.VisitWeight
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lemma 20.6(ii). Exponential sums along a progression -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Visits

variable {X : Type} [MeasurableSpace X] {U : Set (Measure X)}
variable {F : X → X} {g h : X → ℝ} {a b : ℝ} {m : ℕ}
open Real

/-- An exponential sum with the first observation after
m returns, then a gap of twice that length. -/
def series (F : X → X) (ψ : X → ℝ) (m p : ℕ) (x : X) :=
  ∑ j ∈ Finset.range p, ψ (F^[(m+m)*j + m] x)

omit [MeasurableSpace X] in
/-- Series succ. -/
theorem series_succ (F : X → X) (ψ : X → ℝ) (m p : ℕ) (x : X) :
    series F ψ m (p+1) x = ψ (F^[m] x) + series F ψ m p (F^[m+m] x) := by
  unfold series
  rw [Finset.sum_range_succ',Nat.mul_zero,zero_add,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.mul_succ,Nat.add_right_comm,Function.iterate_add_apply]

/-- A product bound for the exponential of the negative sum.
The class is tested after the first half of each gap. -/
theorem moment (hF : Measurable F) (hu : ∀ ν ∈ U, ν univ = 1)
    {ψ : X → ℝ} {t : ℝ} (hg : Step U F (fun x => exp (-ψ x)) m 1)
    (hm : ∀ ν ∈ U, ν.map F^[m] ∈ U)
    (he : ∀ ν ∈ U, (∫ x, exp (-ψ (F^[m] x)) ∂ν) ≤ exp (-2*t)) (p : ℕ) :
    Bound U (fun x => exp (-series F ψ m p x)) (exp (-2*t*p)) := by
  induction p with
  | zero =>
    simp only [series,Finset.range_zero,Finset.sum_empty,neg_zero,Nat.cast_zero,mul_zero,exp_zero]
    refine ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩,zero_le_one,fun ν hn => ?_⟩
    rw [integral_const,Measure.real,hu ν hn,ENNReal.toReal_one,one_smul]
  | succ p ih =>
    have h := hg.delayed hF hm (exp_pos _).le he ih
    simp only [series_succ,neg_add,exp_add]
    rw [Nat.cast_succ,show -2*t*(p+1:ℝ) = -2*t + -2*t*p by ring,exp_add]
    exact h

/-- An exponential moment gives the measure bound for a short sum. -/
theorem lower_tail {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} {b : ℝ}
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (h : (∫ x, exp (-f x) ∂μ) ≤ exp (-2*b)) :
    μ {x | f x < b} ≤ ENNReal.ofReal (exp (-b)) := by
  let E := {x | f x < b}
  have he : MeasurableSet E := measurableSet_lt hf measurable_const
  have hi : Integrable (fun x => exp (-f x)) μ := Integrable.of_bound
    hf.neg.exp.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
      exact neg_nonpos.mpr (hp x))
  have h' : (∫ x, E.indicator (fun _ => exp (-b)) x ∂μ) ≤ exp (-2*b) := by
    refine (integral_mono ((integrable_const _).indicator he) hi ?_).trans h
    intro x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      exact exp_le_exp.mpr (neg_le_neg (le_of_lt hx))
    rw [indicator_of_notMem hx]
    exact (exp_pos _).le
  rw [integral_indicator he,setIntegral_const,smul_eq_mul,
    show -2*b = -b + -b by ring,exp_add] at h'
  change μ E ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E)]
  exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right h' (exp_pos _))

end Flows.Billiards3D.Visits
