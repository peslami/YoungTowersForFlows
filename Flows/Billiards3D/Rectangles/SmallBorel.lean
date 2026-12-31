import Flows.Billiards3D.Rectangles.Statement

/-! # Borel coordinates on the entire product of the section factors -/

open Billiard3D Set
noncomputable section
namespace Flows.Billiards3D.Section.Block

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {A : Block S} {K : ℝ} {U : Chart S K}

/-- Borel affine coordinates. The Lipschitz estimate on the
section suffices even when the ambient chart map is arbitrary off the section. -/
theorem measurable_local (hU : A.Q ⊆ U.domain) (hK : 0 ≤ K) (f : Local K) :
    Measurable (fun z => f.coord (U.coord (A.point z))) := by
  have hl : LipschitzWith ⟨K,hK⟩ (fun p : A.Q => U.coord p.val) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    exact (U.bound p.val ⟨hU p.property,regular_subset S (A.inside p.property)⟩
      q.val ⟨hU q.property,regular_subset S (A.inside q.property)⟩).1
  have hc : Continuous f.coord := by
    exact f.linear.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.sub (continuous_const (y := f.origin)))
  exact hc.measurable.comp (hl.continuous.measurable.comp A.chart.measurable)

/-- Borel functions in Q7. Fix the second coordinate for the
first projection and the first coordinate for the second projection. -/
theorem measurable_axes (hU : A.Q ⊆ U.domain) (hK : 0 ≤ K) (f : Local K)
    {X : A.I → Plane} {Y : A.J → Plane} {x₀ : A.I} {y₀ : A.J}
    (hx : ∀ x, X x = (f.coord (U.coord (A.point (x,y₀)))).1)
    (hy : ∀ y, Y y = (f.coord (U.coord (A.point (x₀,y)))).2) :
    Measurable X ∧ Measurable Y := by
  rw [funext hx,funext hy]
  have h := measurable_local hU hK f
  exact ⟨h.fst.comp (measurable_id.prodMk measurable_const),
    h.snd.comp (measurable_const.prodMk measurable_id)⟩

end Flows.Billiards3D.Section.Block
