module

public import Flows.Framework.Obstructions.ObstructionRight
public import Flows.Framework.Criteria.WordComparison

/-! # Absolute convergence of the transfer series -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    {f : X → ℂ} {D L H : ℝ}

variable (x₀ : X) (u : ι → ℂ)

variable {T u} {r : ℝ}

/-- Geometric bound.
Iterate the supremum estimate without centering. -/
theorem Size.power (hs : Size T u r) (hf : ∀ x, ‖f x‖ ≤ D) (n : ℕ) (x : X) :
    ‖(transfer T u)^[n] f x‖ ≤ r^n*D := by
  induction n generalizing x with
  | zero => simpa using hf x
  | succ n ih =>
    rw [iterate_succ_apply',pow_succ',mul_assoc]
    exact (hs.bound ih x).2

/-- The renewal quotient.
Subtract the convergent series from the numerator
after multiplication by the denominator. The resulting
function is a bounded fixed vector. -/
theorem Control.quotient (h : Control T f D) (ht : Long T) (hu : Close T u)
    (hs : Size T u r) (hr : 0 ≤ r) (hr' : r < 1) (x : X) :
    numerator T x₀ u f x = denominator T x₀ u *
      ∑' n : ℕ, (transfer T u)^[n] f x := by
  let g := fun y => ∑' n : ℕ, (transfer T u)^[n] f y
  have hb := (hasSum_geometric_of_lt_one hr hr').mul_right D
  have ha := hs.power h.bound
  have hw (y : X) := Summable.of_norm_bounded hb.summable (fun n => ha n y)
  have hg (y : X) : ‖g y‖ ≤ (1-r)⁻¹*D :=
    (norm_tsum_le_tsum_norm (hw y).norm).trans
      (((hw y).norm.tsum_le_tsum (fun n => ha n y) hb.summable).trans_eq hb.tsum_eq)
  have he (y : X) : g y = f y + transfer T u g y := by
    have hm := (hs.exchange hb.summable ha y).2
    unfold g
    rw [(hw y).tsum_eq_zero_add,← hm]
    congr 1
    apply tsum_congr
    intro n
    rw [iterate_succ_apply']
  obtain ⟨K,hK⟩ := h.numerator_bound x₀ ht hu
  let v := fun y => 1*numerator T x₀ u f y + (-denominator T x₀ u)*g y
  have hv (y : X) : v y = transfer T u v y := by
    unfold v
    rw [hs.combine hK hg]
    linear_combination h.identity x₀ ht hu y - denominator T x₀ u * he y
  have hl (y : X) : ‖v y‖ ≤ K + ‖denominator T x₀ u‖*((1-r)⁻¹*D) := by
    unfold v
    rw [one_mul]
    refine (norm_add_le _ _).trans (add_le_add (hK y) ?_)
    rw [norm_mul,norm_neg]
    exact mul_le_mul_of_nonneg_left (hg y) (norm_nonneg _)
  simpa only [v,one_mul,neg_mul,← sub_eq_add_neg,sub_eq_zero,g] using hs.unique hr hr' hl hv x

end
end Flows.Framework.YoungStructure.Obstruction
