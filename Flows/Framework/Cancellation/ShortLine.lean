module

public import Flows.Framework.Cancellation.ShortTransfer

/-! # Height regularity after cancellation -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} [IsFiniteMeasure π₀]
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
variable {G : Boxes.Data X Y} {b ρ σ A : ℝ} {k : ℕ}
    {q : Measure ((X × X) × (ℕ → ι))}

open EndpointBounds


/-- Cost up to a logarithmic return count.
The reciprocal width and the exponential moment both grow
at most exponentially in the logarithmic scale. -/
theorem short_line_cost (hc : 0 ≤ C) (ha : 0 < a) (hl : 0 ≤ L) (hd : 0 ≤ D)
    (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℝ, 0 ≤ q → ∀ n : ℕ, (n:ℝ) ≤ D*q →
      ∀ s : ℝ, |s| ≤ R →
      Real.exp (a*|s|) * (Real.exp (L*a*n) * (Real.exp (a*C)*(C/Real.exp (-q)))) ≤
        K*Real.exp (K*q) := by
  let B := Real.exp (a*R)*Real.exp (a*C)*C
  let K := max B (L*a*D+1)
  have hk : L*a*D+1 ≤ K := le_max_right _ _
  refine ⟨K,lt_of_lt_of_le (by positivity) hk,?_⟩
  intro q hq n hn s hs
  have hx : L*a*n+q ≤ K*q := by
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ L*a by positivity),
      mul_le_mul_of_nonneg_right hk hq]
  calc
    _ ≤ Real.exp (a*R) * (Real.exp (L*a*n) * (Real.exp (a*C)*(C/Real.exp (-q)))) := by gcongr
    _ = B * Real.exp (L*a*n+q) := by
      unfold B
      rw [Real.exp_neg,div_inv_eq_mul,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hx)
      (Real.exp_pos _).le (by unfold B; positivity)

/-- Uniform height estimates in unstable coordinates.
Fix the exponent using the roof moment before varying the scale,
the return count, the entry or the base point. -/
theorem short_line (ht : T.ExponentialTail) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ q : ℝ, 0 ≤ q → ∀ n : ℕ, (n:ℝ) ≤ D*q →
      ∀ {u w : Profile X Y} {Q γ : ℝ} {j : ℕ},
      EntryEstimates T (T.entry u w Q j) γ C (Real.exp (-q)) →
      ∀ x y, let F := V.atUnstable (V.stableTransfer n (T.entry u w Q j)) (x,y)
      WeightedHeight F a 0 (K*Real.exp (K*q)) ∧
        ∃ h : SobolevLine F, WeightedHeight (deriv h.value) a 0 (K*Real.exp (K*q)) := by
  obtain ⟨c,L,hc₀,hL,hm⟩ := V.stable_moments ht
  obtain ⟨R,hR⟩ := T.bounded
  let a := c/2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨K,hK,hu⟩ := short_line_cost hc ha hL hd R
  refine ⟨a,K,ha,hK,?_⟩
  intro q hq n hn u w Q γ j hv x y F
  have hr := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq)
  obtain ⟨hf,h,hg⟩ := V.short_transfer hv hc (Real.exp_pos _) hr ha x
    (hm (2*a) (by positivity) (by unfold a; linarith) n x)
  let v := T.B.shift x (V.π y)
  have hs := hu q hq n hn v (hR _ _)
  have hx : Measurable (V.stableTransfer n (T.entry u w Q j) x) :=
    (V.measurable_transfer hv.measurable n).comp (measurable_const.prodMk measurable_id)
  have hy : Measurable F :=
    (V.measurable_atUnstable (V.measurable_transfer hv.measurable n)).comp
      (measurable_const.prodMk measurable_id)
  obtain ⟨k,hk⟩ := h.sub_zero_weight hg ha.le v
  exact ⟨(hf.sub_zero_weight hx ha.le v).relax hy le_rfl hs,k,
    hk.relax (measurable_deriv _) le_rfl hs⟩

end
end Flows.Framework.YoungStructure.Realization
