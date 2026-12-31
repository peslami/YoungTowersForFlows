import Flows.Billiards3D.Rectangles.Clauses

/-! # Pass from exchange of pasts to bounds by the product of marginals -/

open MeasureTheory Set Billiard3D Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Exchange the pasts of two states.
The first output keeps the past of the first state. -/
def exchange (p : (X × Y) × (X × Y)) := ((p.2.1,p.1.2),(p.1.1,p.2.2))

/-- Exchange measurable. -/
theorem exchange_measurable : Measurable (exchange (X := X) (Y := Y)) :=
  (measurable_snd.fst.prodMk measurable_fst.snd).prodMk
    (measurable_fst.fst.prodMk measurable_snd.snd)

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Exchange twice. -/
theorem exchange_twice : Function.Involutive (exchange (X := X) (Y := Y)) := fun _ => rfl

/-- Exchange bounds in both directions.
The reverse inequality follows by applying the same map twice. -/
theorem marginals {μ : Measure (X × Y)} (hμ : μ univ = 1) {K : ℝ≥0∞}
    (h : (μ.prod μ).map exchange ≤ K • μ.prod μ) :
    let ν := (μ.map Prod.fst).prod (μ.map Prod.snd)
    μ ≤ K • ν ∧ ν ≤ K • μ := by
  have : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  intro ν
  have hm := exchange_measurable (X := X) (Y := Y)
  have he : ((μ.prod μ).map exchange).map Prod.snd = ν := by
    unfold ν
    rw [Measure.map_map measurable_snd hm,Measure.map_prod_map μ μ measurable_fst measurable_snd]
    rfl
  have h₁ := Measure.map_mono h measurable_snd
  rw [he,Measure.map_smul K measurable_snd.aemeasurable,Measure.map_snd_prod,hμ,one_smul] at h₁
  have h₂ := Measure.map_mono h hm
  rw [Measure.map_map hm hm,exchange_twice.comp_self,Measure.map_id,
    Measure.map_smul K hm.aemeasurable] at h₂
  have h₃ := Measure.map_mono h₂ measurable_snd
  rw [Measure.map_smul K measurable_snd.aemeasurable,he,Measure.map_snd_prod,hμ,one_smul] at h₃
  exact ⟨h₃,h₁⟩

namespace Block

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}
    (A : Block S)

/-- Embedded. -/
theorem embedded : MeasurableEmbedding A.point :=
  (MeasurableEmbedding.subtype_coe A.measurable).comp A.chart.measurableEmbedding

/-- Point range. -/
theorem point_range : range A.point = A.Q := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact (A.chart z).property
  intro hp
  exact ⟨A.chart.symm ⟨p,hp⟩,congrArg Subtype.val (A.chart.apply_symm_apply _)⟩

/-- The normalized restriction of the actual section measure. -/
theorem mass_one (hs : flat S univ = 1) : A.mass univ = 1 := by
  have : IsFiniteMeasure (flat S) := ⟨by rw [hs]; exact ENNReal.one_lt_top⟩
  rw [mass,smul_apply,smul_eq_mul,A.embedded.comap_apply,image_univ,
    A.point_range,ENNReal.inv_mul_cancel A.positive.ne' (measure_ne_top _ _)]

/-- Mass map. -/
theorem mass_map : A.mass.map A.point = (flat S A.Q)⁻¹ • (flat S).restrict A.Q := by
  rw [mass,Measure.map_smul _ A.embedded.measurable.aemeasurable,
    A.embedded.map_comap,A.point_range]

end Block
end Flows.Billiards3D.Section
