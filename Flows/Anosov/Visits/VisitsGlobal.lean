module

public import Flows.Anosov.Visits.VisitsSmaller

/-! # Exponential decay for observables of negative mean -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

omit [ChartedSpace Space M] in
/-- Integral over a finite cover.
Sum the local bounds for a nonnegative integrable function. -/
theorem cover_bound {E : M → Set M} {s : Finset M} (ho : ∀ p, IsOpen (E p))
    (hs : univ ⊆ ⋃ p ∈ s, E p) (hi : Integrable F μ) (hp : ∀ x, 0 ≤ F x) :
    (∫ x, F x ∂μ) ≤ ∑ p ∈ s, ∫ x in E p, F x ∂μ := by
  have hh (p : M) : Integrable ((E p).indicator F) μ :=
    hi.indicator (ho p).measurableSet
  simp_rw [← integral_indicator (ho _).measurableSet]
  rw [← integral_finsetSum s (fun p _ => hh p)]
  apply integral_mono hi (integrable_finsetSum s (fun p _ => hh p))
  intro x
  obtain ⟨p,hp',hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  have hn (q : M) (_ : q ∈ s) : 0 ≤ (E q).indicator F x := by
    by_cases h : x ∈ E q <;> simp [h,hp x]
  exact (Set.indicator_of_mem hx F).symm.le.trans (Finset.single_le_sum hn hp')

variable [IsFiniteMeasure μ]

/-- Global product bound.
Use compactness to choose a finite cover independent of time and exponent. -/
theorem product_bound (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hμ : ∀ p, Nonempty (ProductChart A μ p))
    {α : ℝ} (ha : 0 < α) (hF : Framework.HolderControl F α B) :
    ProductBound A μ F := by
  classical
  have : CompactSpace M := A.compact
  choose E D ho hp hd he using fun p => neighborhood_product (hμ p).some ha hF
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover E ho
    (fun p _ => mem_iUnion.mpr ⟨p,hp p⟩)
  have hn : 0 ≤ ∑ p ∈ s, D p := Finset.sum_nonneg fun p _ => (hd p).le
  refine ⟨(∑ p ∈ s, D p)+1,by positivity,?_⟩
  intro ρ hρ hρ' t ht' u hu
  obtain ⟨hp',he'⟩ := split_integral ht (hF.continuous ha) ρ t u
  rw [he',hp']
  have hi := (factors (μ := μ) A (hF.continuous ha) ρ t u).2.2
  refine (cover_bound ho hs hi (fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le)).trans ?_
  refine (Finset.sum_le_sum (fun p _ => he p ρ ⟨hρ,hρ'⟩ t ht' u hu)).trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (integral_nonneg fun _ => (exp_pos _).le)) (integral_nonneg fun _ => (exp_pos _).le)

/-- Exponential decay from local product structure.
Combine ergodicity and the product bound for all sufficiently small exponents. -/
theorem exponential (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hb : ∀ p, Nonempty (ProductChart A μ p))
    {α : ℝ} (hα : 0 < α) (hF : Framework.HolderControl F α B) (hm : (∫ x, F x ∂μ) < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ Ioc 0 ε, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t, 0 ≤ t →
      (∫ x, exp (ρ * total A F t x) ∂μ) ≤ C * exp (-c*t) :=
  from_product ht he hμ hα hF hm (product_bound ht hb hα hF)


end Flows.Anosov.Visits
