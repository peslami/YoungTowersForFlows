module

public import Flows.Anosov.Visits.VisitsBefore

/-! # Iteration with a doubled exponent -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]

/-- Contracting interval with a square root.
Use the convergence along ergodic averages at twice the exponent. -/
theorem doubled_contracting (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hF : Measurable F) (hb : ∀ x, |F x| ≤ B)
    (hm : (∫ x, F x ∂μ) < 0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ ρ u : ℝ, ρ ∈ Ioc 0 ε ∧ 0 < u ∧ C * √(moment A μ F (2*ρ) u) < 1 := by
  obtain ⟨K,hK,hk⟩ := amplitude hm (sq_pos_of_pos hC)
  obtain ⟨u,hp,hu,h⟩ := borel_limit ht he hμ hF hb
  obtain ⟨n,h₁,h₂⟩ := (((h K hK).const_mul (C^2)).eventually (gt_mem_nhds hk) |>.and
    (hu.eventually (eventually_ge_atTop (K/ε)))).exists
  have hr := (div_le_iff₀ (hp n)).mpr ((div_le_iff₀ hε).mp h₂ |>.trans_eq (mul_comm _ _))
  refine ⟨K/u n/2,u n,⟨by have := hp n; positivity,by linarith only [hr,hε]⟩,hp n,?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hn : 0 ≤ moment A μ F (K / u n) (u n) := integral_nonneg fun _ => (exp_pos _).le
  have hs : (C * √(moment A μ F (K/u n) (u n)))^2 < 1 := by
    rw [mul_pow,Real.sq_sqrt hn]
    exact h₁
  nlinarith only [hs,sq_nonneg (C * √(moment A μ F (K/u n) (u n)) - 1)]

/-- Exponential decay with a doubled exponent.
Use a single contracting interval to iterate the mixed estimate. -/
theorem doubled_exponent (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hF : Measurable F) (hb : ∀ x, |F x| ≤ B)
    (hm : (∫ x, F x ∂μ) < 0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (h : ∀ ρ ∈ Ioc 0 ε, ∀ t, 0 ≤ t → ∀ u, 0 ≤ u →
      moment A μ F ρ (t+u) ≤ C * moment A μ F ρ t * √(moment A μ F (2*ρ) u)) :
    ∃ ρ D c : ℝ, ρ ∈ Ioc 0 ε ∧ 0 < c ∧ ∀ t, 0 ≤ t → moment A μ F ρ t ≤ exp (D-c*t) := by
  obtain ⟨ρ,u,hr,hu,hk⟩ := doubled_contracting ht he hμ hF hb hm hC hε
  obtain ⟨x⟩ := A.connected.toNonempty
  have hn := (abs_nonneg _).trans (hb x)
  obtain ⟨D,c,hc,hi⟩ := iterate_factor hu (I := moment A μ F ρ)
    (fun _ _ => integral_nonneg fun _ => (exp_pos _).le)
    (fun _ hs hu' => borel_small A hμ hF hb hn hr.1 hs hu')
    (fun t ht' => by rw [add_comm u t,mul_right_comm]; exact h ρ hr t ht' u hu.le) hk
  exact ⟨ρ,D,c,hr,hc,hi⟩

end Flows.Anosov.Visits
