module

public import Flows.Anosov.Visits.VisitsFractional

/-! # Time translation of the improper integral -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

/-- Uniform lower bound.
Retain the integral over the first unit interval. -/
theorem improper_lower (A : Flow M) (hF : Continuous F)
    (hf : ∀ x, |F x| ≤ B) (hb : 0 ≤ B) (x : M) :
    ENNReal.ofReal (exp (-B)) ≤ improper A F x := by
  refine le_trans ?_ (improper_series A hF hf hb x).1
  have h := le_tsum (fun n : ℕ => ENNReal.ofReal (exp (total A F n x))) 0
  have hh : 1 ≤ ∑' n : ℕ, ENNReal.ofReal (exp (total A F n x)) := by
    simpa [total] using h
  simpa only [mul_one] using mul_le_mul_right hh (ENNReal.ofReal (exp (-B)))

/-- Splitting at a fixed time.
Factor the translated tail even if the improper integral diverges. -/
theorem improper_split (A : Flow M) (hF : Continuous F) {t : ℝ} (ht : 0 ≤ t) (x : M) :
    improper A F x = (∫⁻ u in Ico (0:ℝ) t, ENNReal.ofReal (exp (total A F u x))) +
      ENNReal.ofReal (exp (total A F t x)) * improper A F (A.act t x) := by
  have he : Ici (0:ℝ) = Ico 0 t ∪ Ici t := by
    ext a
    simp only [mem_Ici,mem_union,mem_Ico]
    constructor
    · intro h
      exact (lt_or_ge a t).imp (fun h' => ⟨h,h'⟩) id
    exact fun h => h.elim (fun h' => h'.1) (le_trans ht)
  have hd : Disjoint (Ico 0 t) (Ici t) :=
    disjoint_left.mpr fun _ h h' => h.2.not_ge h'
  rw [improper,he,lintegral_union measurableSet_Ici hd]
  congr 1
  rw [← lintegral_indicator measurableSet_Ici,← lintegral_add_left_eq_self _ t,
    improper,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro u
  by_cases hu : 0 ≤ u
  · simp [hu,total_add A hF,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  simp [hu]


end Flows.Anosov.Visits
