module

public import Flows.Anosov.Orientation.OrientationEntropy
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The half-weight lift of a measure -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Double.Section
variable {M N : Type} [MetricSpace M] [MetricSpace N] [MeasurableSpace M]
    [MeasurableSpace N] [BorelSpace M] [BorelSpace N] {p : Double M N}
    (s : p.Section) (μ : Measure M)

/-- Lifted measure.
Assign weight one half to each of the two measurable choices. -/
def lift : Measure N :=
  (2:ℝ≥0∞)⁻¹ • (μ.map s.pick + μ.map (p.twin ∘ s.pick))

/-- Sum over a fiber.
Evaluate the function at the selected point and its opposite. -/
def both (f : N → ℝ≥0∞) (x : M) := f (s.pick x) + f (p.twin (s.pick x))

omit [BorelSpace M] [BorelSpace N] in
/-- Symmetric formula.
Express the fiber sum starting at either point of the fiber. -/
theorem both_proj (f : N → ℝ≥0∞) (x : N) :
    s.both f (p.proj x) = f x + f (p.twin x) := by
  rcases (p.fiber _ _).mp (s.right (p.proj x)) with h|h
  · rw [both,h]
  rw [both,h,p.twice,add_comm]

omit [BorelSpace M] in
/-- Measurability of the sum.
Use the section and continuity of sheet exchange. -/
theorem measurable_both {f : N → ℝ≥0∞} (hf : Measurable f) :
    Measurable (s.both f) :=
  (hf.comp s.regular).add (hf.comp (p.flip.measurable.comp s.regular))

omit [BorelSpace M] in
/-- Integration on the cover.
Integrate half the fiber sum against the base measure. -/
theorem formula {f : N → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂s.lift μ) = (2:ℝ≥0∞)⁻¹ * ∫⁻ x, s.both f x ∂μ := by
  unfold lift both
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_add_measure,
    lintegral_map hf s.regular,lintegral_map hf (p.flip.measurable.comp s.regular),
    lintegral_add_left (show Measurable (fun x => f (s.pick x)) from hf.comp s.regular)]
  rfl

omit [BorelSpace M] in
/-- Independence of the section.
Compare the symmetric sums on all fibers. -/
theorem independent (t : p.Section) : s.lift μ = t.lift μ := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [s.formula μ hf,t.formula μ hf]
  have he : s.both f = t.both f := by
    funext y
    obtain ⟨x,rfl⟩ := p.onto y
    rw [s.both_proj,t.both_proj]
  rw [he]

/-- Projection of the lift.
Each fiber contributes its full mass to the projected point. -/
theorem push : MeasurePreserving p.proj (s.lift μ) μ := by
  refine ⟨p.cont.measurable,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf p.cont.measurable,s.formula μ (show Measurable (fun x => f (p.proj x)) from hf.comp p.cont.measurable)]
  simp only [both,twin_proj,s.right]
  rw [lintegral_add_left hf,← two_mul,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num)
    (by finiteness),one_mul]

/-- Preservation of unit mass.
Use the projection identity on the whole space. -/
theorem unit (hμ : μ univ = 1) : s.lift μ univ = 1 := by
  have h := congrArg (fun m : Measure M => m univ) (s.push μ).map_eq
  change (Measure.map _ _) univ = μ univ at h
  rwa [Measure.map_apply p.cont.measurable MeasurableSet.univ,preimage_univ,hμ] at h

end Flows.Anosov.Double.Section
