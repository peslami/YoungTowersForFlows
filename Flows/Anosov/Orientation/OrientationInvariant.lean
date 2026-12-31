module

public import Flows.Anosov.Orientation.OrientationHalf

/-! # Support and invariance of the lifted measure -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Double.Section
variable {M N : Type} [MetricSpace M] [MetricSpace N] [MeasurableSpace M]
    [MeasurableSpace N] [BorelSpace M] [BorelSpace N] {p : Double M N}
    (s : p.Section) (μ : Measure M)

omit [BorelSpace M] in
/-- Full support upstairs.
Project a nonempty open set and use the positive sum on its fibers. -/
theorem support [Measure.IsOpenPosMeasure μ] : Measure.IsOpenPosMeasure (s.lift μ) := by
  constructor
  intro U ho hn h
  have hs : p.proj '' U ⊆ s.pick ⁻¹' U ∪ (p.twin ∘ s.pick) ⁻¹' U := by
    rintro _ ⟨x,hx,rfl⟩
    rcases (p.fiber _ _).mp (s.right (p.proj x)) with hh|hh
    · exact .inl (by rwa [mem_preimage,hh])
    exact .inr (by rwa [mem_preimage,Function.comp_apply,hh,p.twice])
  have hz := Measure.IsOpenPosMeasure.open_pos (μ := μ) _ (p.opened U ho) (hn.image p.proj)
  rw [lift,smul_apply,smul_eq_mul,add_apply,Measure.map_apply
    s.regular ho.measurableSet,Measure.map_apply
      (p.flip.measurable.comp s.regular) ho.measurableSet] at h
  exact hz (le_bot_iff.mp ((measure_mono hs).trans ((measure_union_le _ _).trans_eq
    ((mul_eq_zero.mp h).resolve_left (by simp)))))

variable [ChartedSpace Space M] [ChartedSpace Space N] {A : Flow M} {B : Flow N}

omit [BorelSpace M] in
/-- Invariance of the lift.
Use the permutation of the two points over the moving base point. -/
theorem invariant (h : p.Lifts A B) {t : ℝ} (ht : MeasurePreserving (A.act t) μ μ) :
    MeasurePreserving (B.act t) (s.lift μ) (s.lift μ) := by
  have hm := (B.spatial t).continuous.measurable
  refine ⟨hm,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hm,s.formula μ (show Measurable (fun x => f (B.act t x)) from hf.comp hm),s.formula μ hf]
  have he : s.both (fun x => f (B.act t x)) = s.both f ∘ A.act t := by
    funext y
    obtain ⟨x,rfl⟩ := p.onto y
    rw [s.both_proj,Function.comp_apply,← h,s.both_proj,
      h.twin]
  rw [he]
  simp only [Function.comp_apply]
  rw [← lintegral_map (s.measurable_both hf) ht.measurable,ht.map_eq]

end Flows.Anosov.Double.Section
