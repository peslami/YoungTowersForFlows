module

public import Flows.Anosov.Visits.VisitsWeightedChart

/-! # Weighted product on the whole manifold -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {G : M → ℝ} {H L C τ : ℝ}

/-- Global doubled estimate.
Sum over a finite cover with constants independent of both elapsed times. -/
theorem ExpenseVariation.product (h : ExpenseVariation A F G L)
    (ht : ∀ s, MeasurePreserving (A.act s) μ μ) (hm : μ univ = 1)
    (hF : Continuous F) (hG : Measurable G) (hg : ∀ x, |G x| ≤ H)
    (hf : ∀ᵐ x ∂μ, improper A F x ≠ ∞) (hC : 0 ≤ C)
    (hi : (∫⁻ x, (improper A F x)^τ ∂μ) ≤ ENNReal.ofReal C)
    (hw : ∀ p, Nonempty (ProductChart A μ p)) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ ∈ Ioc (0:ℝ) 1, (2*ρ)*L ≤ τ → ∀ t, 0 ≤ t → ∀ u, 0 ≤ u →
      moment A μ G ρ (t+u) ≤ D * moment A μ G ρ t * √(moment A μ G (2*ρ) u) := by
  classical
  have : CompactSpace M := A.compact
  choose E D ho hp hd he using fun p => h.local_bound ht hm hF hG hg hf hC hi (hw p).some
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover E ho
    (fun p _ => mem_iUnion.mpr ⟨p,hp p⟩)
  have hn : 0 ≤ ∑ p ∈ s, D p := Finset.sum_nonneg fun p _ => (hd p).le
  refine ⟨(∑ p ∈ s, D p)+1,by positivity,?_⟩
  intro ρ hr hρ t ht' u hu
  obtain ⟨_,hi',_,he'⟩ := split_borel ht hG hg ρ ht' hu
  rw [he']
  refine (cover_bound ho hs hi' (fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le)).trans ?_
  refine (Finset.sum_le_sum (fun p _ => he p ρ hr hρ t ht' u hu)).trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (integral_nonneg fun _ => (exp_pos _).le)) (Real.sqrt_nonneg _)

end Flows.Anosov.Visits
