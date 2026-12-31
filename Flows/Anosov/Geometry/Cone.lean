module

public import Flows.Anosov.Geometry.Slope

/-! # Uniform convergence of transported cones -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter Real
open scoped Topology
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Decay of the slope factors.
Divide the contracting estimate by the expanding one. -/
theorem slope_rates :
    ∃ D a : ℝ, 0 < D ∧ 0 < a ∧ ∀ n : ℕ, ∀ x,
      A.st n x / A.un n x ≤ D * exp (-a*n) ∧
      A.un (-n) x / A.st (-n) x ≤ D * exp (-a*n) := by
  obtain ⟨C,c,a,_,hC,hc,ha,_,h⟩ := A.strong_rates
  refine ⟨C/c,2*a,div_pos hC hc,by positivity,fun n x => ?_⟩
  have h₁ {s u : ℝ} (hs : s ≤ C*exp (-a*n)) (hu : c*exp (a*n) ≤ u) :
      s/u ≤ C/c * exp (-(2*a)*n) := by
    calc
      _ ≤ C*exp (-a*n)/(c*exp (a*n)) :=
        div_le_div₀ (by positivity) hs (by positivity) hu
      _ = _ := by
        rw [← div_mul_div_comm,← exp_sub,show -a*n - a*n = -(2*a)*n by ring]
  obtain ⟨hu,_,hs,hs',_,hu'⟩ := h n x
  exact ⟨h₁ hs hu,h₁ hu' hs'⟩

/-- Uniform slope convergence.
The initial line and the initial point may both vary with the iteration. -/
theorem slope_limit (R : ℝ) : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ x, ∀ r : ℝ, |r| ≤ R →
      |A.st n x / A.un n x * r| < ε ∧ |A.un (-n) x / A.st (-n) x * r| < ε := by
  intro ε hε
  obtain ⟨D,a,hD,ha,h⟩ := A.slope_rates
  have h₀ : Tendsto (fun n : ℕ => D * exp (-a*n) * R) atTop (𝓝 0) := by
    have h₁ := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha
    have h₂ := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h₁)
    simpa [Function.comp_def,neg_mul] using (h₂.const_mul D).mul_const R
  filter_upwards [h₀.eventually (gt_mem_nhds hε)] with n hn
  intro x r hr
  have h₁ {s : ℝ} (hs : 0 < s) (hs' : s ≤ D * exp (-a*n)) : |s*r| < ε := by
    rw [abs_mul,abs_of_pos hs]
    exact (mul_le_mul hs' hr (abs_nonneg _) (by positivity)).trans_lt hn
  exact ⟨h₁ (div_pos (A.factor_pos A.stable_line _ _) (A.factor_pos A.unstable_line _ _))
      (h n x).1,
    h₁ (div_pos (A.factor_pos A.unstable_line _ _) (A.factor_pos A.stable_line _ _))
      (h n x).2⟩

/-- Convergence of the transported cones.
Transport the axes along with the representatives of the quotient lines. -/
theorem cone_limit (R : ℝ) : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ p, ∀ u w, A.Axes p u w → ∀ r : ℝ, |r| ≤ R → ∀ v : TangentSpace I₃ p,
      (A.Slope p u w r v → ∃ u' w' s, A.Axes (A.act n p) u' w' ∧ |s| < ε ∧
        A.Slope (A.act n p) u' w' s (A.push n p v)) ∧
      (A.Slope p w u r v → ∃ u' w' s, A.Axes (A.act (-n) p) u' w' ∧ |s| < ε ∧
        A.Slope (A.act (-n) p) w' u' s (A.push (-n) p v)) := by
  intro ε hε
  filter_upwards [A.slope_limit R ε hε] with n hn
  intro p u w h r hr v
  constructor
  · intro hv
    exact ⟨_,_,_,h.transport n,(hn p r hr).1,
      hv.push n (A.factor_pos A.unstable_line _ _) (A.factor_pos A.stable_line _ _)⟩
  · intro hv
    exact ⟨_,_,_,h.transport (-n),(hn p r hr).2,
      hv.push (-n) (A.factor_pos A.stable_line _ _) (A.factor_pos A.unstable_line _ _)⟩

end Flows.Anosov.Flow
