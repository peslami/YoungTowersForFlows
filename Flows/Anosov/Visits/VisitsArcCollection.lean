module

public import Flows.Anosov.Visits.VisitsFixedArcs

/-! # Simultaneous estimates on finitely many families -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F χ : M → ℝ} {K : ℝ≥0} {φ : ℝ → ℝ} {B H η a τ C : ℝ}
open Flow Transverse Metric
variable {b : Chart M} {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ} {G : ℝ × ℝ → ℝ}
    {c L : ℝ} {z : ℝ × ℝ} {r : ℝ}
    [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ]

/-- Fourth power of the weight.
Choose the exponent small enough for the fourth power. -/
theorem WeightBound.fourth {P : Measure M → Prop} (h : WeightBound A χ a P)
    (hχ : Visit χ) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ ξ, P ξ →
      (∀ᵐ x ∂ξ, deficit A χ a x ≠ ∞) ∧
      (∀ R : ℝ, 0 ≤ R → ξ {x | ENNReal.ofReal R < deficit A χ a x} ≤
        ENNReal.ofReal (D * exp (-(4*ε)*R))) ∧
      ∀ ρ ∈ Ioc (0:ℝ) ε, (∫⁻ x, weight A χ a ρ x ^ 4 ∂ξ) ≤ ENNReal.ofReal D := by
  obtain ⟨ρ,D,hρ,hD,hw⟩ := h
  refine ⟨ρ/4,D,by positivity,hD,?_⟩
  intro ξ hξ
  obtain ⟨hf,ht⟩ := hχ.tail A hρ hD.le (hw ξ hξ)
  refine ⟨hf,fun R _ => ?_,?_⟩
  · rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact ht R
  intro r hr
  exact (lintegral_mono (weight_power A χ a (n := 4) (ε := r) (ρ := ρ)
    (by push_cast; linarith [hr.2]))).trans (hw ξ hξ)

omit [MetricSpace M] [ChartedSpace Space M] [BorelSpace M] in
/-- Finite collections.
Choose the constants simultaneously over the given families. -/
theorem finite_families {ι : Type*} {P : ι → Measure M → Prop}
    (s : Finset ι) (f : ℝ → M → ℝ≥0∞)
    (h : ∀ i ∈ s, ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ Ioc (0:ℝ) ε, ∃ D : ℝ, 0 < D ∧ ∀ ξ, P i ξ →
      (∫⁻ p, f ρ p ∂ξ) ≤ ENNReal.ofReal D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ Ioc (0:ℝ) ε, ∃ D : ℝ, 0 < D ∧ ∀ ξ, (∃ i ∈ s, P i ξ) →
      (∫⁻ p, f ρ p ∂ξ) ≤ ENNReal.ofReal D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,one_pos,fun _ _ => ⟨1,one_pos,fun _ h' => by simp at h'⟩⟩
  | @insert i s _ ih =>
    obtain ⟨ε,hε,hc⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨δ,hδ,hd⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨min ε δ,lt_min hε hδ,?_⟩
    intro ρ hr
    obtain ⟨C,hC,h₁⟩ := hc ρ ⟨hr.1,hr.2.trans (min_le_left _ _)⟩
    obtain ⟨D,_,h₂⟩ := hd ρ ⟨hr.1,hr.2.trans (min_le_right _ _)⟩
    refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
    rintro ξ ⟨j,hj,hj'⟩
    rcases Finset.mem_insert.mp hj with rfl|hs
    · exact (h₁ ξ hj').trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    exact (h₂ ξ ⟨j,hs,hj'⟩).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

omit [BorelSpace M] in
/-- Joint power and weight estimates.
Use the same measures for the two bounds. -/
theorem common_bounds {ι : Type*} {P : ι → Measure M → Prop} (s : Finset ι)
    (h : ∀ i ∈ s, PowerBound A F (P i) ∧ WeightBound A χ a (P i)) :
    PowerBound A F (fun ξ => ∃ i ∈ s, P i ξ) ∧
    WeightBound A χ a (fun ξ => ∃ i ∈ s, P i ξ) := by
  refine ⟨finite_families (P := P) s (fun τ p => (improper A F p)^τ) (fun i hi => (h i hi).1),?_⟩
  obtain ⟨ε,hε,he⟩ := finite_families (P := P) s (weight A χ a) (by
    intro i hi
    obtain ⟨ε,D,hε,hD,hd⟩ := (h i hi).2.smaller
    exact ⟨ε,hε,fun ρ hr => ⟨D,hD,hd ρ hr⟩⟩)
  obtain ⟨D,hD,hd⟩ := he ε ⟨hε,le_rfl⟩
  exact ⟨ε,D,hε,hD,hd⟩

/-- Terminal estimates.
Combine the two bounds under ergodicity and local product structure. -/
theorem Cutoff.terminal_bounds (h : Cutoff K φ) (hχ : Visit χ)
    (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hw : ∀ p, Nonempty (ProductChart A μ p))
    (R : Heights A b) (hi : InBox μ b m) (hd : Density m ν σ R.I R.J G c C)
    (N : Heights.Neighborhood A b z r) (hl : 0 < L)
    (hη : 0 < η) (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3) :
    PowerBound A F (Family μ R N ν σ c L) ∧
    WeightBound A (visits A F χ φ) a (Family μ R N ν σ c L) :=
  ⟨family_power ht he hμ hw R hi hd N hη hF hn hl,
    h.family_weight hχ hh hF hη R hi hd N hl (h.global_tail hχ ht he hμ hw hη hh hF hn ha hm)⟩

end Flows.Anosov.Visits
