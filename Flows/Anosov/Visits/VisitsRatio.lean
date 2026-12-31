module

public import Flows.Anosov.Visits.VisitsDeficit

/-! # Time translation of the weight -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {χ : M → ℝ} {a ε t : ℝ} {x : M}

/-- Later deficit.
Estimate the deficit after advancing the initial point. -/
theorem Visit.later (h : Visit χ) (ht : 0 ≤ t) (hx : deficit A χ a x ≠ ∞) :
    deficit A χ a (A.act t x) ≠ ∞ ∧
    (deficit A χ a (A.act t x)).toReal ≤
      (deficit A χ a x).toReal + (total A χ t x - a*t) := by
  apply finite_bound
  intro s hs
  have hu := at_duration hx (add_nonneg ht hs)
  rw [h.add] at hu
  linarith

/-- Earlier deficit.
Use nonnegativity on the initial interval. -/
theorem Visit.earlier (h : Visit χ) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (hx : deficit A χ a (A.act t x) ≠ ∞) :
    deficit A χ a x ≠ ∞ ∧ (deficit A χ a x).toReal ≤
      a*t + (deficit A χ a (A.act t x)).toReal := by
  apply finite_bound
  intro s hs
  rcases le_total s t with hst|hst
  · exact (sub_le_self _ (h.nonneg A hs x)).trans
      ((mul_le_mul_of_nonneg_left hst ha).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg))
  have hu := at_duration hx (sub_nonneg.mpr hst)
  have hv := h.add A t (s-t) x
  rw [show t + (s-t) = s by ring] at hv
  linarith [h.nonneg A ht x]

/-- Weight ratio.
Exponentiate both finite bounds along the orbit. -/
theorem Visit.ratio (h : Visit χ) (ha : 0 ≤ a) (ht : 0 ≤ t) (he : 0 ≤ ε)
    (hx : deficit A χ a x ≠ ∞) :
    deficit A χ a (A.act t x) ≠ ∞ ∧
    (weight A χ a ε (A.act t x)).toReal / (weight A χ a ε x).toReal ∈
      Icc (exp (-a*ε*t)) (exp (ε * total A (fun y => χ y - a) t x)) := by
  obtain ⟨hf,hu⟩ := h.later ht hx
  have hl := (h.earlier ha ht hf).2
  have hv : total A (fun y => χ y - a) t x = total A χ t x - a*t := by
    rw [total,total,intervalIntegral.integral_sub (h.integrable A x _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t a]
  refine ⟨hf,?_⟩
  simp only [weight,hf,hx,ite_false,ENNReal.toReal_ofReal (exp_pos _).le,hv]
  rw [← exp_sub,mem_Icc,exp_le_exp,exp_le_exp]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl he]
  linarith [mul_le_mul_of_nonneg_left hu he]


end Flows.Anosov.Visits
