module

public import Flows.Framework.Cancellation.VariableMean

/-! # Square bounds from the conditional exponential moment -/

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


/-- Nonnegative preceding time.
Each inverse branch lands inside its own strip, where the
roof has a positive lower bound. -/
theorem preceding_nonneg (n : ℕ) (p : X × (ℕ → ι)) : 0 ≤ preceding (T := T) n p := by
  induction n generalizing p with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (T.positive.le.trans
      (T.lower _ (mem_iUnion.mpr ⟨p.2 0,T.strips.inside _ _⟩))) (ih (backward T.B p))

/-- Squared cost of moving the height origin.
Use the conditional exponential moment at twice the weight
exponent. The square root restores the original exponent. -/
theorem preceding_square {n : ℕ} {x : X}
    (hm : V.moment (2*a) n x ≤ ENNReal.ofReal (Real.exp (L*(2*a)*n))) (D : ℝ) :
    let B := fun y => Real.exp (a * preceding (T := T) n (x,y)) * D
    Measurable B ∧ Integrable (fun y => B y ^ 2) (V.E.K x) ∧
      (∫ y, B y ^ 2 ∂V.E.K x) ≤ (Real.exp (L*a*n)*D)^2 := by
  intro B
  let f := fun y => Real.exp (2*a * preceding (T := T) n (x,y))
  have hx := (measurable_preceding (T := T) n).comp
    (measurable_const (a := x) |>.prodMk measurable_id)
  have hf : Measurable f := (measurable_const.mul hx).exp
  have hp : 0 ≤ᵐ[V.E.K x] f := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hi : Integrable f (V.E.K x) :=
    ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr
      (hm.trans_lt ENNReal.ofReal_lt_top)⟩
  have hu : (∫ y, f y ∂V.E.K x) ≤ Real.exp (L*(2*a)*n) := by
    apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi hp]
    exact hm
  have he : (fun y => B y ^ 2) = (fun y => f y * D^2) := by
    funext y
    unfold B f
    rw [mul_pow,← Real.exp_nat_mul]
    push_cast
    ring_nf
  refine ⟨(measurable_const.mul hx).exp.mul measurable_const,he.symm ▸ hi.mul_const _,?_⟩
  rw [he,integral_mul_const,mul_pow,← Real.exp_nat_mul]
  push_cast
  rw [show 2*(L*a*n) = L*(2*a)*n by ring]
  exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

end
end Flows.Framework.YoungStructure.Realization
