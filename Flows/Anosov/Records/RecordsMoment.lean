module

public import Flows.Anosov.Records.RecordsEstimate
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exponential integrability of the delay -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} {Q : Set X} {n k : ℕ} {x : X}
    {h : ℕ → X → ℝ} {cell : ℕ → X → Set X} {D : ℝ}

open scoped Function
variable [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {τ : X → ℕ} {B c r : ℝ}

/-- Individual waiting times.
Use the tail one step before each positive level. -/
theorem delay_mass (hu : ν.real univ ≤ 1) (hb : 0 ≤ B)
    (ht : ∀ k : ℕ, ν.real {x | k < τ x} ≤ B * exp (-(c*k))) (j : ℕ) :
    ν.real {x | τ x = j} ≤ (1 + B * exp c) * exp (-(c*j)) := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,neg_zero,exp_zero,mul_one]
    exact ((measureReal_mono (subset_univ _)).trans hu).trans
      (le_add_of_nonneg_right (mul_nonneg hb (exp_pos _).le))
  | succ j =>
    have hs : {x | τ x = j+1} ⊆ {x | j < τ x} :=
      fun _ hx => (Nat.lt_succ_self j).trans_eq (Eq.symm hx)
    refine ((measureReal_mono hs).trans (ht j)).trans ?_
    calc
      _ = (B*exp c)*exp (-(c*(↑(j+1 : ℕ) : ℝ))) := by
        rw [mul_assoc,← exp_add,Nat.cast_succ]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le

/-- Integral majorant.
Sum the level estimates with the exponential weight. -/
def momentBound (B c r : ℝ) := ∑' j : ℕ, (1+B*exp c)*exp (j*(r-c))

/-- Exponential integral.
Choose the exponent below the decay rate. -/
theorem moment (hu : ν.real univ ≤ 1) (hb : 0 ≤ B)
    (ht : ∀ k : ℕ, ν.real {x | k < τ x} ≤ B * exp (-(c*k)))
    (hm : Measurable τ) (hr : r < c) :
    Integrable (fun x => exp (r*τ x)) ν ∧
      (∫ x, exp (r*τ x) ∂ν) ≤ momentBound B c r := by
  let E (j : ℕ) := {x | τ x = j}
  let f (x : X) := exp (r*τ x)
  have hE (j) : MeasurableSet (E j) := measurableSet_eq_fun hm measurable_const
  have hd : Pairwise (Disjoint on E) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  have he : ⋃ j, E j = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨τ x,rfl⟩
  have hn (x) : ‖f x‖ = f x := Real.norm_of_nonneg (exp_pos _).le
  have heq (j : ℕ) : (fun _ => exp (r*j)) =ᵐ[ν.restrict (E j)] f := by
    filter_upwards [ae_restrict_mem (hE j)] with x hx
    change τ x = j at hx
    simp only [f,hx]
  have hi (j) : IntegrableOn f (E j) ν :=
    (integrableOn_const (measure_ne_top ν (E j))).congr (heq j)
  have hv (j : ℕ) : (∫ x in E j, f x ∂ν) ≤ (1+B*exp c)*exp (j*(r-c)) := by
    rw [← integral_congr_ae (heq j),setIntegral_const,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (delay_mass hu hb ht j) (exp_pos _).le).trans_eq ?_
    rw [mul_assoc (1+B*exp c),← exp_add]
    congr 2
    ring
  have hb' := (Real.summable_exp_nat_mul_iff.mpr (sub_neg.mpr hr)).mul_left (1+B*exp c)
  have hs : Summable (fun j => ∫ x in E j, f x ∂ν) :=
    hb'.of_nonneg_of_le (fun _ => integral_nonneg fun _ => (exp_pos _).le) hv
  have hu' := integrableOn_iUnion_of_summable_integral_norm hi (by simpa only [hn] using hs)
  have hh := integral_iUnion (μ := ν) (f := f) hE hd hu'
  rw [he,integrableOn_univ] at hu'
  rw [he,setIntegral_univ] at hh
  exact ⟨hu',hh.trans_le (hs.tsum_le_tsum hv hb')⟩

end Flows.Anosov.Records
