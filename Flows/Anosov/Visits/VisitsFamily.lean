module

public import Flows.Anosov.Visits.VisitsSigned

/-! # Uniform bounds on short arcs and the ambient space -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Transverse Metric
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {b : Chart M}
    {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ} {H : ℝ × ℝ → ℝ}
    {c C α : ℝ} {z : ℝ × ℝ} {r L : ℝ}
    [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure μ]

/-- Family of measures.
Include the ambient measure and all eligible normalized arcs. -/
def Family (μ : Measure M) (R : Heights A b)
    (N : Heights.Neighborhood A b z r) (ν σ : Measure ℝ) (c L : ℝ) (ξ : Measure M) :=
  ξ = μ ∨ ∃ Q ⊆ R.I, ∃ V ⊆ R.J, ∃ T : Set ℝ,
    MeasurableSet Q ∧ MeasurableSet V ∧ MeasurableSet T ∧
    ENNReal.ofReal L ≤ ENNReal.ofReal c * ν Q * σ V * volume T ∧
    Q ×ˢ V ⊆ ball z N.ρ ∧
    MapsTo (shiftHeight (Function.uncurry R.u)) ((Q ×ˢ V) ×ˢ T) b.target ∧
    ∃ y ∈ V, ∃ s ∈ T, ξ = arcMeasure ν Q (fun x => strong R ((x,y),s))

/-- Uniform decay.
Require the same bound for every measure in the family. -/
def Decay (A : Flow M) (F : M → ℝ) (P : Measure M → Prop) (ρ D d : ℝ) :=
  ∀ ξ, P ξ → ∀ t : ℝ, 0 ≤ t →
    (∫⁻ x, ENNReal.ofReal (future A F ρ t x) ∂ξ) ≤ ENNReal.ofReal (D*exp (-d*t))

/-- Common exponential bound.
Use the smaller of the two rates and the larger prefactor. -/
theorem family_decay (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hb : ∀ p, Nonempty (ProductChart A μ p))
    (R : Heights A b) (h : InBox μ b m) (hd : Density m ν σ R.I R.J H c C)
    (N : Heights.Neighborhood A b z r) (ha : 0 < α) (hF : Framework.HolderControl F α B)
    (hm : (∫ x, F x ∂μ) < 0) (hl : 0 < L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ Ioc 0 ε, ∃ D d : ℝ, 0 < D ∧ 0 < d ∧
      Decay A F (Family μ R N ν σ c L) ρ D d := by
  obtain ⟨ε,hε,hε'⟩ := exponential ht he hμ hb ha hF hm
  obtain ⟨u,hu,hu'⟩ := arc_exponential ht he hμ hb R h hd N ha hF hm hl
  refine ⟨min ε u,lt_min hε hu,?_⟩
  intro ρ hr
  obtain ⟨D,d,hD,hd',ht'⟩ := hε' ρ ⟨hr.1,hr.2.trans (min_le_left _ _)⟩
  obtain ⟨E,e,hE,he',ht''⟩ := hu' ρ ⟨hr.1,hr.2.trans (min_le_right _ _)⟩
  refine ⟨max D E,min d e,hD.trans_le (le_max_left _ _),lt_min hd' he',?_⟩
  intro ξ hξ t ht₀
  rcases hξ with rfl|⟨Q,hQ,V,hV,T,hq,hv,hT,hw,hs,hz,y,hy,s,hs',rfl⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal
      (show Integrable (future A F ρ t) ξ from moment_integrable A (hF.continuous ha) ρ t)
      (ae_of_all _ fun _ => (exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ((ht' t ht₀).trans ?_)
    exact mul_le_mul (le_max_left _ _) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) ht₀))
      (exp_pos _).le (hD.le.trans (le_max_left _ _))
  refine (ht'' t ht₀ Q hQ V hV T hq hv hT hw hs hz y hy s hs').trans ?_
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul (le_max_right _ _) (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) ht₀))
    (exp_pos _).le (hD.le.trans (le_max_left _ _))


end Flows.Anosov.Visits
