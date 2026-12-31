import Flows.Billiards3D.Exchange.SwapWords
import Flows.Billiards3D.Exchange.Coded

/-! # A metric limit of inequalities on finite words -/

open Set Billiard3D Real MeasureTheory Filter Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}

/-- A countable base on the model.
The metric projection from the physical phase space has Lipschitz constant one. -/
theorem model_countable (S : Projection T M) : SecondCountableTopology M := by
  let X := T.config ×ˢ sphere (0:E3) 1
  let f : X → M := fun x => S.project x
  have hl : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    change dist (S.project x) (S.project y) ≤ dist (x:X).val (y:X).val
    rw [S.metric x x.property y y.property]
    refine (ciInf_le ⟨0,Set.forall_mem_range.mpr (fun _ => dist_nonneg)⟩ 0).trans_eq ?_
    simp [tshift,lattice_zero]
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,he⟩ := (show y ∈ S.project '' X by rw [show S.project '' X = univ from S.range]; exact mem_univ y)
    exact ⟨⟨x,hx⟩,he⟩
  have := hs.denseRange.separableSpace hl.continuous
  exact UniformSpace.secondCountable_of_separable _

/-- Pass from all positive thickenings to a measure inequality.
It suffices to test closed subsets of the metric model. -/
theorem limit_comparison {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K : ℝ}
    (h : ∀ s : Set X, IsClosed s → ∀ ε : ℝ, 0 < ε →
      μ s ≤ ENNReal.ofReal K * ν (thickening ε s)) :
    μ ≤ ENNReal.ofReal K • ν := by
  have hc (s : Set X) (hs : IsClosed s) : μ s ≤ ENNReal.ofReal K * ν s := by
    have ht := tendsto_measure_thickening_of_isClosed
      (μ := ν) ⟨1,one_pos,measure_ne_top _ _⟩ hs
    exact ge_of_tendsto (ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top))
      (eventually_mem_nhdsWithin.mono fun ε hε => h s hs ε hε)
  refine Measure.le_iff.mpr ?_
  intro A hA
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ _),smul_apply,smul_eq_mul]
  exact iSup_le fun s => iSup_le fun hs => iSup_le fun ht =>
    (hc s ht).trans (mul_le_mul_right (measure_mono hs) _)


namespace Block

/-- The section measure and the paired map in the chart.
The mass of the rectangle has not been divided out. -/
abbrev Domain (A : Block S) := A.I × A.J
/-- Section measure. -/
def sectionMeasure (A : Block S) := (flat S).comap A.point
/-- Points. -/
def points (A : Block S) := Prod.map A.point A.point

variable (A : Block S)
/-- Points embed. -/
theorem points_embed : MeasurableEmbedding A.points := A.embedded.prodMap A.embedded

/-- Section measure finite. -/
theorem sectionMeasure_finite (hT : T.FiniteHorizon) : IsFiniteMeasure A.sectionMeasure := by
  have : IsFiniteMeasure (flat S) := ⟨by rw [flat_one hT S]; exact ENNReal.one_lt_top⟩
  exact ⟨by rw [sectionMeasure,A.embedded.comap_apply]; exact measure_lt_top _ _⟩

/-- Paired image. -/
theorem paired_image (hT : T.FiniteHorizon) (U : Set (A.Domain × A.Domain)) :
    (A.sectionMeasure.prod A.sectionMeasure) U =
      ((flat S).prod (flat S)) (A.points '' U) := by
  have := A.sectionMeasure_finite hT
  have : IsFiniteMeasure (flat S) := ⟨by rw [flat_one hT S]; exact ENNReal.one_lt_top⟩
  have hU : A.points '' U ⊆ A.Q ×ˢ A.Q := by
    rintro _ ⟨p,_,rfl⟩
    exact ⟨(A.chart p.1).property,(A.chart p.2).property⟩
  have he : (A.sectionMeasure.prod A.sectionMeasure).map A.points =
      ((flat S).prod (flat S)).restrict (A.Q ×ˢ A.Q) := by
    rw [points,← Measure.map_prod_map _ _ A.embedded.measurable A.embedded.measurable,
      sectionMeasure,A.embedded.map_comap,A.point_range,Measure.prod_restrict]
  rw [← Measure.restrict_eq_self _ hU,← he,A.points_embed.map_apply,
    A.points_embed.injective.preimage_image]

/-- Reduce comparison in the chart to closed tests on the model.
The right side is allowed to use the entire section measure. -/
theorem in_chart [BorelSpace M] (hT : T.FiniteHorizon) {K : ℝ}
    {μ : Measure (A.Domain × A.Domain)} [IsFiniteMeasure μ]
    (h : ∀ s : Set (M × M), IsClosed s → ∀ ε : ℝ, 0 < ε →
      μ (A.points ⁻¹' s) ≤ ENNReal.ofReal K * ((flat S).prod (flat S)) (thickening ε s)) :
    μ ≤ ENNReal.ofReal K • A.sectionMeasure.prod A.sectionMeasure := by
  have := model_countable S
  have : IsFiniteMeasure (flat S) := ⟨by rw [flat_one hT S]; exact ENNReal.one_lt_top⟩
  have he : μ.map A.points ≤ ENNReal.ofReal K • (flat S).prod (flat S) := by
    refine limit_comparison ?_
    intro s hs ε hε
    rw [A.points_embed.map_apply]
    exact h s hs ε hε
  refine Measure.le_iff.mpr ?_
  intro U _
  have hl := he (A.points '' U)
  rw [A.points_embed.map_apply,A.points_embed.injective.preimage_image,smul_apply] at hl
  rwa [smul_apply,A.paired_image hT]

end Block

end Flows.Billiards3D.Section
