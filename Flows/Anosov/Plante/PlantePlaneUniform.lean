module

public import Flows.Anosov.Plante.PlantePlaneComponent
public import Flows.Anosov.Plante.PlanteTransfer

/-! # Uniform centered inverse charts -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
open Plane
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {x y z : G.level 0}
section
open Cover
variable (B : G.Cover) (ht : A.TopMixing)

/-- Common chart radius.
Use compactness to choose one radius for all centers. -/
theorem Cover.uniform : ∃ r : ℝ, 0 < r ∧ ∀ x : G.level 0, ∃ Q : G.Square,
    x ∈ (B.flat Q ht).source ∧ ball (B.flat Q ht x) r ⊆ (B.flat Q ht).target := by
  let := isCompact_iff_compactSpace.mp (G.level_compact 0)
  let P := fun (r : ℝ) (x : G.level 0) => ∃ Q : G.Square,
    x ∈ (B.flat Q ht).source ∧ ball (B.flat Q ht x) r ⊆ (B.flat Q ht).target
  have hp : ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ (univ : Set (G.level 0)), P r x := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    obtain ⟨Q,hx⟩ := Square.nearby x
    let d := B.flat Q ht
    have hh : x ∈ d.source := by rwa [show d.source = _ from B.flat_source Q ht]
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (d.open_target.mem_nhds (d.map_source hh))
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod (gt_mem_nhds (half_pos hr))
      (inter_mem (d.open_source.mem_nhds hh)
        ((d.continuousAt hh) (ball_mem_nhds _ (half_pos hr))))] with p h
    refine ⟨Q,h.2.1,fun u hu => hs ?_⟩
    exact mem_ball.mpr ((dist_triangle _ (d p.2) _).trans_lt
      ((add_lt_add ((mem_ball.mp hu).trans h.1) (mem_ball.mp h.2.2)).trans_eq (add_halves r)))
  obtain ⟨r,h₁,h₂⟩ := (hp.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)) |>.and
    self_mem_nhdsWithin).exists
  exact ⟨r,h₂,fun x => h₁ x (mem_univ _)⟩

/-- Selected square.
Choose a square admitting the common radius about the given point. -/
def Cover.selected (x : G.level 0) := ((B.uniform ht).choose_spec.2 x).choose

/-- Selected chart.
Use the flat chart in the chosen square. -/
def Cover.atPoint (x : G.level 0) := B.flat (B.selected ht x) ht

/-- Membership of the center.
Use the specification of the chosen square. -/
theorem Cover.at_mem (x : G.level 0) : x ∈ (B.atPoint ht x).source :=
  ((B.uniform ht).choose_spec.2 x).choose_spec.1

/-- Centered inverse chart.
Translate the origin to the chart coordinate of the center before inverting. -/
def Cover.centered_chart (x : G.level 0) : OpenPartialHomeomorph E (G.level 0) :=
  let d := B.atPoint ht x
  (Homeomorph.addLeft (d x)).transOpenPartialHomeomorph d.symm

/-- Center identity.
Evaluate the inverse chart at the translated origin. -/
theorem Cover.center (x : G.level 0) : B.centered_chart ht x 0 = x := by
  change (B.atPoint ht x).symm (B.atPoint ht x x + 0) = _
  rw [add_zero,(B.atPoint ht x).left_inv (B.at_mem ht x)]

/-- Uniform domain.
Use the target ball guaranteed by the choice of square. -/
theorem Cover.fits (x : G.level 0) :
    ball 0 (B.uniform ht).choose ⊆ (B.centered_chart ht x).source := by
  intro u hu
  apply ((B.uniform ht).choose_spec.2 x).choose_spec.2
  change B.atPoint ht x x + u ∈ ball (B.atPoint ht x x) _
  rwa [mem_ball,dist_eq_norm,add_sub_cancel_left,← dist_zero_right,← mem_ball]

/-- Image membership.
The centered parametrization lies in the source of the selected chart. -/
theorem Cover.centered_mem {x : G.level 0} {u : E} (hu : u ∈ (B.centered_chart ht x).source) :
    B.centered_chart ht x u ∈ (B.atPoint ht x).source :=
  (B.atPoint ht x).map_target (show B.atPoint ht x x + u ∈ (B.atPoint ht x).target from hu)

/-- Coordinate formula.
The displacement adds to the center coordinate. -/
theorem Cover.centered_eq {x : G.level 0} {u : E} (hu : u ∈ (B.centered_chart ht x).source) :
    B.atPoint ht x (B.centered_chart ht x u) = B.atPoint ht x x + u :=
  (B.atPoint ht x).right_inv hu

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
