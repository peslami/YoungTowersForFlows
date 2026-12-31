module

public import Flows.Framework.InvariantDensity.TransferBounds

/-! # Uniform estimates for transfer iterates

A normalized density with the word distortion bound retains both
properties after one application of the transfer operator.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable [MeasurableSpace X] {B : BranchData X Y ι} {q : ι → X → ℝ}
    {F : X → X} {A : ι → Set X} {μ : Measure X}
variable [MetricSpace X] {lam ζ C D : ℝ} {f : X → ℝ}

/-- Regular density. The integral is taken
against the original reference measure. -/
structure RegularDensity (μ : Measure X) (f : X → ℝ) (ζ D : ℝ) : Prop extends LogRegular f ζ D where
  measurable : Measurable f
  mass : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = 1

namespace ReferenceLaw
variable (g : ReferenceLaw B q F A μ) (d : Past.Distortion B q lam ζ C)
include g

omit [MetricSpace X] in
/-- Nonempty alphabet. Coverage of a space of
mass one gives at least one branch. -/
theorem alphabet : Nonempty ι := by
  by_contra he
  have h := ae_iff.mp g.cover
  have hu : {x | x ∉ ⋃ i, A i} = univ := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,mem_univ,iff_true]
    exact fun ⟨i,_⟩ => he ⟨i⟩
  rw [hu,g.mass] at h
  exact one_ne_zero h

variable [Countable ι]
include d

/-- One transfer. The comparison of positive
summands passes to their convergent sum. -/
theorem regular_transfer (h : RegularDensity μ f ζ (distortionBound lam ζ C)) :
    RegularDensity μ (transfer B q f) ζ (distortionBound lam ζ C) := by
  have hb := fun x => (h.bounds d.diameter d.exponent d.geometric.1 g.mass h.mass x).2
  have hs := g.summable_transfer d h.pos hb
  refine ⟨LogRegular.of_compare ?_ ?_,g.measurable_transfer h.measurable,
    (g.transfer_mass d h.measurable h.pos hb).trans h.mass⟩
  · intro x
    obtain ⟨i⟩ := g.alphabet
    exact (hs x).tsum_pos (fun j => (d.weighted h.toLogRegular j |>.pos x).le)
      i ((d.weighted h.toLogRegular i).pos x)
  · intro x y
    unfold transfer
    rw [← tsum_mul_left]
    exact (hs x).tsum_le_tsum (fun i => (d.weighted h.toLogRegular i).compare x y)
      ((hs y).mul_left _)

/-- Uniform logarithmic regularity. Start with
the density one. The logarithmic constant does not grow with the
number of transfers. -/
theorem iterates (n : ℕ) :
    RegularDensity μ ((transfer B q)^[n] (fun _ => 1)) ζ (distortionBound lam ζ C) := by
  induction n with
  | zero =>
    refine ⟨⟨fun _ => one_pos,fun x y => ?_⟩,measurable_const,?_⟩
    · simpa using mul_nonneg d.geometric.1 (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) ζ)
    · simp [g.mass]
  | succ n ih =>
    rw [iterate_succ_apply']
    exact g.regular_transfer d ih

/-- Uniform positive bounds. Both constants are
independent of the iterate and of the evaluation point. -/
theorem iterate_bounds (n : ℕ) (x : X) :
    Real.exp (-distortionBound lam ζ C) ≤ (transfer B q)^[n] (fun _ => 1) x ∧
    (transfer B q)^[n] (fun _ => 1) x ≤ Real.exp (distortionBound lam ζ C) :=
  (g.iterates d n).bounds d.diameter d.exponent d.geometric.1 g.mass (g.iterates d n).mass x

end ReferenceLaw
end Flows.Framework
