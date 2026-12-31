module

public import Flows.Anosov.Visits.VisitsFamily

/-! # A common exponent for the required signs -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {δ ρ d D : ℝ}
    {P : Measure M → Prop}

omit [BorelSpace M] in
/-- Relaxation of constants.
Increase the prefactor and decrease the rate. -/
theorem Decay.weaken (h : Decay A F P ρ D d) (hD : 0 < D)
    {C c : ℝ} (hC : D ≤ C) (hc : c ≤ d) : Decay A F P ρ C c := by
  intro ξ hξ t ht
  refine (h ξ hξ t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul hC (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) ht))
    (exp_pos _).le (hD.le.trans hC)

omit [BorelSpace M] in
/-- Simultaneous decay.
Choose an exponent strictly between zero and one that works for all required signs. -/
theorem simultaneous {m : ℝ}
    (h : ∀ a : Bool, a = true ∨ m = 0 → ∃ ε : ℝ, 0 < ε ∧
      ∀ ρ ∈ Ioc 0 ε, ∃ D d : ℝ, 0 < D ∧ 0 < d ∧ Decay A (signed F δ a) P ρ D d) :
    ∃ ρ D d : ℝ, ρ ∈ Ioo (0:ℝ) 1 ∧ 0 < D ∧ 0 < d ∧
      ∀ a : Bool, a = true ∨ m = 0 → Decay A (signed F δ a) P ρ D d := by
  let b := if m = 0 then false else true
  have hb : b = true ∨ m = 0 := by by_cases hm : m = 0 <;> simp [b,hm]
  obtain ⟨ε,hε,hu⟩ := h true (Or.inl rfl)
  obtain ⟨η,hη,hv⟩ := h b hb
  let ρ := min (min ε η) (1/2)
  have hr : 0 < ρ := lt_min (lt_min hε hη) (by norm_num)
  have hr' : ρ ≤ min ε η := min_le_left _ _
  obtain ⟨D,d,hD,hd,h₁⟩ := hu ρ ⟨hr,hr'.trans (min_le_left _ _)⟩
  obtain ⟨E,e,hE,he,h₂⟩ := hv ρ ⟨hr,hr'.trans (min_le_right _ _)⟩
  refine ⟨ρ,max D E,min d e,⟨hr,(show ρ ≤ 1/2 from min_le_right _ _).trans_lt
    (by norm_num)⟩,hD.trans_le (le_max_left _ _),lt_min hd he,?_⟩
  rintro a (rfl|hm)
  · exact h₁.weaken hD (le_max_left _ _) (min_le_left _ _)
  cases a
  · rw [show false = b by simp [b,hm]]
    exact h₂.weaken hE (le_max_right _ _) (min_le_right _ _)
  exact h₁.weaken hD (le_max_left _ _) (min_le_left _ _)


end Flows.Anosov.Visits
