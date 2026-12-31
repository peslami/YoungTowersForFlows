module

public import Flows.Anosov.Visits.VisitsArcCollection

/-! # Compatibility of the exponents for visits -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F χ : M → ℝ} {K : ℝ≥0} {φ : ℝ → ℝ} {B H η a τ C : ℝ}
variable {P : Measure M → Prop} {D k c : ℝ}

/-- Comparison before expansion.
Bound visits on all initial subintervals by a terminal loss. -/
def Before (A : Flow M) (F χ : M → ℝ) (a C c D : ℝ) :=
  ∀ x y : M, deficit A χ a y ≠ ∞ → ∀ t : ℝ, improper A F (A.act t x) ≠ ∞ →
    (∀ s ∈ Icc 0 t, dist (A.act s y) (A.act s x) ≤ C*exp (-c*(t-s))) →
    ∀ u : ℝ, 0 ≤ u → u ≤ t → total A χ u y - total A χ u x ≤ loss A F D (A.act t x)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Ordinary comparison.
Use contraction without a reciprocal cutoff. -/
theorem ordinary_before (A : Flow M) (F : M → ℝ) (hh : Framework.HolderControl χ η H)
    (he : 0 < η) (hC : 0 ≤ C) (hc : 0 < c) (a : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ Before A F χ a C c D := by
  have hH := hh.nonneg
  let D := H*C^η*(c*η)⁻¹
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D,hd,?_⟩
  intro x y _ t _ ht u hu hut
  have hs (s : ℝ) (hs : s ∈ Icc 0 u) :
      dist (A.act s y) (A.act s x) ≤ C*exp (-c*(u-s)) := by
    apply (ht s ⟨hs.1,hs.2.trans hut⟩).trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sub_le_sub hut le_rfl) (neg_nonpos.mpr hc.le))) hC
  refine (abs_le.mp (Passage.together hh he hu hC hc (Or.inr rfl) hs)).2.trans ?_
  exact le_mul_of_one_le_right hd (le_add_of_nonneg_right posLog_nonneg)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Constant cutoff.
Recover the original visits with the constant one. -/
theorem constant_cutoff (A : Flow M) (F χ : M → ℝ) :
    Cutoff 0 (fun _ => 1) ∧ visits A F χ (fun _ => 1) = χ := by
  refine ⟨⟨fun _ _ => ⟨zero_le_one,le_rfl⟩,fun _ _ _ _ _ => le_rfl,
    (LipschitzWith.const (1:ℝ)).lipschitzOnWith⟩,?_⟩
  funext x
  simp [visits]

omit [BorelSpace M] in
/-- Choice of exponent.
Satisfy both the weight and logarithmic cost restrictions. -/
theorem common_exponent (hp : PowerBound A F P) (hw : WeightBound A χ a P)
    (hD : 0 ≤ D) :
    ∃ τ ρ L : ℝ, 0 < τ ∧ 0 < ρ ∧ 0 < L ∧ ρ*D ≤ τ ∧ ∀ ξ, P ξ →
      (∫⁻ x, (improper A F x)^τ ∂ξ) ≤ ENNReal.ofReal L ∧
      (∫⁻ x, weight A χ a ρ x ∂ξ) ≤ ENNReal.ofReal L := by
  obtain ⟨τ,hτ,ht⟩ := hp
  obtain ⟨U,hu,h₁⟩ := ht τ ⟨hτ,le_rfl⟩
  obtain ⟨ε,V,hε,_,h₂⟩ := hw.smaller
  let ρ := min ε (τ/(D+1))
  have hr : 0 < ρ := lt_min hε (by positivity)
  have he : ρ * (D+1) ≤ τ := (le_div_iff₀ (by positivity : 0 < D+1)).mp (min_le_right _ _)
  refine ⟨τ,ρ,max U V,hτ,hr,hu.trans_le (le_max_left _ _),by linarith,fun ξ hξ => ?_⟩
  exact ⟨(h₁ ξ hξ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
    (h₂ ρ ⟨hr,min_le_left _ _⟩ ξ hξ).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩

/-- Past comparison in both cases.
Combine ordinary and cutoff visits. -/
theorem Cutoff.either_before (h : Cutoff K φ) (hχ : Visit χ) (A : Flow M)
    (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hC : 0 ≤ C) (hc : 0 < c) (h₀ : φ 0 = 0 ∨ φ = fun _ => 1) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ Before A F (visits A F χ φ) a C c D := by
  rcases h₀ with h₀|rfl
  · exact h.before hχ A hh hF he hC hc h₀ ha
  rw [(constant_cutoff A F χ).2]
  exact ordinary_before A F hh he hC hc a

end Flows.Anosov.Visits
