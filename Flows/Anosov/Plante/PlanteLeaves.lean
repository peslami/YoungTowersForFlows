module

public import Flows.Anosov.Plante.PlanteDivergence
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Images of complete plaques in a coordinate square -/

@[expose] public section
open Set Filter Metric AffineMap
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {a : Axis} {x y z : G.level 0}

section
open Square
variable (P Q : G.Square)

/-- Longitudinal coordinate.
Read the coordinate along the plaque in the chosen chart. -/
def Square.longitudinal (a : Axis) (x : G.level 0) := a.along (Q.d.chart x)

/-- Bounds on both coordinates.
Apply the maximum norm description of a square. -/
theorem Square.both (a : Axis) (hx : x ∈ Q.region) :
    Q.longitudinal a x ∈ closedBall (a.along Q.z) Q.r ∧
    Q.coord a x ∈ closedBall (a.label Q.z) Q.r := by
  have h : dist (Q.d.chart x) Q.z ≤ Q.r := mem_closedBall.mp hx.2
  rw [a.metric,max_le_iff] at h
  exact h

/-- Criterion for plaque membership.
Use the center label and the longitudinal bound. -/
theorem Square.plaque_of (a : Axis) (hx : x ∈ Q.d.chart.source)
    (ht : Q.longitudinal a x ∈ closedBall (a.along Q.z) Q.r)
    (hy : Q.coord a x = a.label Q.z) : x ∈ Q.plaque a := by
  refine ⟨⟨hx,?_⟩,hy⟩
  change Q.d.chart x ∈ closedBall Q.z Q.r
  rw [mem_closedBall,a.metric,max_le_iff,show a.label (Q.d.chart x) = _ from hy,dist_self]
  exact ⟨mem_closedBall.mp ht,Q.pos.le⟩

/-- Plaque through a point.
Keep its label fixed throughout the closed square. -/
def Square.fiber (a : Axis) (x : G.level 0) :=
  {y ∈ Q.region | Q.coord a y = Q.coord a x}

/-- Parametrization of the plaque.
Vary the longitudinal coordinate over the entire interval. -/
theorem Square.fiber_image (a : Axis) (hx : x ∈ Q.region) :
    Q.fiber a x = (fun t => Q.d.point (a.pair t (Q.coord a x))) ''
      closedBall (a.along Q.z) Q.r := by
  apply subset_antisymm
  · rintro y ⟨hy,h⟩
    refine ⟨_,(Q.both a hy).1,?_⟩
    rw [← h]
    simp only [longitudinal,coord,a.pair_eq]
    exact Q.d.chart.left_inv hy.1
  rintro _ ⟨t,ht,rfl⟩
  have h : a.pair t (Q.coord a x) ∈ closedBall Q.z Q.r := by
    rw [mem_closedBall,a.metric,a.pair_along,a.pair_label]
    exact max_le (mem_closedBall.mp ht) (mem_closedBall.mp (Q.both a hx).2)
  have he : Q.d.chart (Q.d.point (a.pair t (Q.coord a x))) = _ :=
    Q.d.chart.right_inv (Q.inside h)
  exact ⟨⟨Q.d.chart.map_target (Q.inside h),by
    change Q.d.chart (Q.d.point (a.pair t (Q.coord a x))) ∈ closedBall Q.z Q.r
    rwa [he]⟩,by rw [coord,he,a.pair_label]⟩

/-- Connectedness within a plaque.
Use the parametrization by an interval. -/
theorem Square.preconnected (a : Axis) (hx : x ∈ Q.region) :
    IsPreconnected (Q.fiber a x) := by
  rw [Q.fiber_image a hx]
  apply (convex_closedBall _ _).isPreconnected.image
  intro t ht
  have h : a.pair t (Q.coord a x) ∈ closedBall Q.z Q.r := by
    rw [mem_closedBall,a.metric,a.pair_along,a.pair_label]
    exact max_le (mem_closedBall.mp ht) (mem_closedBall.mp (Q.both a hx).2)
  exact ((Q.d.point_continuous (Q.inside h)).comp (f := fun t => a.pair t (Q.coord a x))
    (a.pair_continuous _).continuousAt).continuousWithinAt

/-- Label along a segment.
Interpolate two points of equal label. -/
theorem Square.along_label (a : Axis) (u v : ℝ × ℝ) (h : a.label u = a.label v) (t : ℝ) :
    a.label (lineMap u v t) = a.label u := by
  rw [lineMap_apply_module]
  cases a
  · change u.1 = v.1 at h
    simp only [Axis.label,Prod.fst_add,Prod.smul_fst,smul_eq_mul,h]
    ring
  change u.2 = v.2 at h
  simp only [Axis.label,Prod.snd_add,Prod.smul_snd,smul_eq_mul,h]
  ring

/-- Constancy after a return.
Apply the segment identity while the image stays in the target chart. -/
theorem Square.constant (a : Axis) (n : ℕ) (hx : x ∈ Q.region)
    (hy : y ∈ Q.fiber a x)
    (h : MapsTo (G.moveInt (a.step n)) (Q.fiber a x) P.d.chart.source) :
    P.coord a (G.moveInt (a.step n) x) = P.coord a (G.moveInt (a.step n) y) := by
  let u := Q.d.chart x
  let v := Q.d.chart y
  have h₁ : a.label u = a.label v := hy.2.symm
  have h₂ (t) (ht : t ∈ Icc (0:ℝ) 1) : lineMap u v t ∈ closedBall Q.z Q.r :=
    (convex_closedBall _ _).lineMap_mem hx.2 hy.1.2 ht
  have h₃ (t) (ht : t ∈ Icc (0:ℝ) 1) : Q.d.point (lineMap u v t) ∈ Q.fiber a x := by
    have he : Q.d.chart (Q.d.point (lineMap u v t)) = _ :=
      Q.d.chart.right_inv (Q.inside (h₂ t ht))
    exact ⟨⟨Q.d.chart.map_target (Q.inside (h₂ t ht)),by
      change Q.d.chart (Q.d.point (lineMap u v t)) ∈ closedBall Q.z Q.r
      rw [he]
      exact h₂ t ht⟩,by rw [coord,he]; exact along_label a u v h₁ t⟩
  have he := Q.d.along_constant P.d (a.step n) a h₁
    (fun t ht => Q.inside (h₂ t ht)) (fun t ht => h (h₃ t ht))
  rw [Transverse.transition,Transverse.transition,
    show Q.d.point u = x from Q.d.chart.left_inv hx.1,
    show Q.d.point v = y from Q.d.chart.left_inv hy.1.1] at he
  exact he

/-- Confinement of images meeting the central plaque.
Uniform contraction keeps the entire image in the chart. -/
theorem Square.stays (a : Axis) : ∀ᶠ n in atTop, ∀ x ∈ Q.region, x ∈ P.pre a n →
    MapsTo (G.moveInt (a.step n)) (Q.fiber a x) P.d.chart.source := by
  obtain ⟨δ,hδ,he⟩ := P.compact.exists_thickening_subset_open P.d.chart.open_source
    (fun _ h => h.1)
  filter_upwards [Q.contract a hδ] with n h x hx hp y hy
  exact he (mem_thickening_iff.mpr ⟨_,hp.1,h y hy.1 x hx hy.2⟩)

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
