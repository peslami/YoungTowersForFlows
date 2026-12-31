module

public import Flows.Anosov.Arcs.ArcInverse
public import Flows.Anosov.Arcs.ArcMotion

/-! # A uniform slab about the unstable origins -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
open Flows.Anosov.Flow Visits Transverse Records Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A}

/-- A uniform slab for the strong origins.
The two sides defining each origin may have distinct starting heights. -/
theorem origin_slab (Q : PlaqueDomain U)
    (ha : ∀ x ∈ Q.origins.I, ∀ y ∈ Q.origins.J, Q.origins.accessible x y) :
    ∃ h > 0, MapsTo (shiftHeight (Function.uncurry Q.origins.u))
      (slab Q.origins h) U.b.target := by
  let R := Q.origins
  let E := R.I ×ˢ R.J
  let g := fun z : ℝ × ℝ => (z,R.u z.1 z.2)
  have he : IsCompact E := Q.first.prod Q.second
  have hg : ContinuousOn g E := by
    have hh := (continuous_shifts R he).1.comp
      (continuousOn_id.prodMk (continuousOn_const (c := (0:ℝ))))
      (show MapsTo (fun z => (z,(0:ℝ))) E (E ×ˢ univ) from fun _ hz => ⟨hz,mem_univ _⟩)
    simpa [Function.comp_def,shiftHeight,g,Function.uncurry] using hh
  have ht : g '' E ⊆ U.b.target := by
    rintro _ ⟨z,hz,rfl⟩
    have hu := (ha z.1 hz.1 z.2 hz.2).2.1.last
    simp only [advance,Flow.height,integral_x,integral_y] at hu
    exact hu
  obtain ⟨r,hr,hs⟩ := (he.image_of_continuousOn hg).exists_thickening_subset_open
    U.b.open_target ht
  refine ⟨r/2,half_pos hr,?_⟩
  intro z hz
  apply hs
  apply ball_subset_thickening (mem_image_of_mem g hz.1) r
  change dist (z.1,z.2 + R.u z.1.1 z.1.2) (z.1,R.u z.1.1 z.1.2) < r
  rw [Prod.dist_eq,dist_self,Real.dist_eq,add_sub_cancel_right]
  exact max_lt hr ((abs_le.mpr hz.2).trans_lt (half_lt_self hr))

end Flows.Anosov.Arcs
