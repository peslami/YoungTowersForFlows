module

public import Flows.Anosov.Plante.PlanteInterval
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Charts from the two transverse scales -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {x y z : G.level 0}

section
open Square

/-- Rectangles in coordinate balls.
Bound both coordinates separately. -/
theorem Square.rectangle_in_ball {p u v : ℝ × ℝ} {r : ℝ}
    (hu : u ∈ ball p r) (hv : v ∈ ball p r) : uIcc u v ⊆ ball p r := by
  have he : ball p r = ball p.1 r ×ˢ ball p.2 r := (ball_prod_same p.1 p.2 r).symm
  rw [he] at hu hv ⊢
  rw [uIcc_prod_eq]
  exact prod_mono ((convex_ball _ _).ordConnected.uIcc_subset hu.1 hv.1)
    ((convex_ball _ _).ordConnected.uIcc_subset hu.2 hv.2)

/-- Intermediate labels.
Project the coordinate rectangle onto a single axis. -/
theorem Square.labels_between (a : Axis) {w u v : ℝ × ℝ} (hw : w ∈ uIcc u v) :
    a.label w ∈ uIcc (a.label u) (a.label v) := by
  rw [uIcc_prod_eq] at hw
  cases a
  · exact hw.1
  exact hw.2

/-- Small connected rectangles.
Join nearby points inside a neighborhood with labels between the two endpoint values. -/
theorem Square.rectangle (Q : G.Square) (a : Axis) (hx : x ∈ Q.core)
    {U : Set (G.level 0)} (hu : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V, ∃ S : Set (G.level 0), S ⊆ U ∧ y ∈ S ∧ z ∈ S ∧
      IsPreconnected S ∧ MapsTo (Q.coord a) S (uIcc (Q.coord a y) (Q.coord a z)) := by
  let d := Q.d.chart
  have h : x ∈ d.source := hx.1
  have hd := d.map_source h
  have hp : d.symm ⁻¹' U ∈ 𝓝 (d x) :=
    d.symm.continuousAt hd (by rwa [d.left_inv h])
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (d.open_target.mem_nhds hd) hp)
  refine ⟨_,inter_mem (d.open_source.mem_nhds h)
    ((d.continuousAt h) (ball_mem_nhds _ hr)),?_⟩
  rintro y ⟨hy,hy'⟩ z ⟨hz,hz'⟩
  let K := uIcc (d y) (d z)
  have hK : K ⊆ d.target ∩ d.symm ⁻¹' U :=
    (rectangle_in_ball hy' hz').trans hs
  have hc : IsPreconnected K := by
    rw [show K = _ from uIcc_prod_eq (d y) (d z)]
    exact isPreconnected_uIcc.prod isPreconnected_uIcc
  refine ⟨d.symm '' K,?_,⟨d y,left_mem_uIcc,d.left_inv hy⟩,
    ⟨d z,right_mem_uIcc,d.left_inv hz⟩,
    hc.image d.symm (d.symm.continuousOn.mono (fun _ hw => (hK hw).1)),?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact (hK hw).2
  rintro _ ⟨w,hw,rfl⟩
  change a.label (d (d.symm w)) ∈ _
  rw [d.right_inv (hK hw).1]
  exact labels_between a hw

end

section
open Cover
variable (B : G.Cover) (Q : G.Square)

/-- Flat chart.
Apply the two scale changes in the section coordinates. -/
def Cover.flat (ht : A.TopMixing) : OpenPartialHomeomorph (G.level 0) (ℝ × ℝ) :=
  Q.d.chart.trans ((B.axis_chart ht Q .stable).prod (B.axis_chart ht Q .unstable))

/-- Domain of the flat chart.
Express the open coordinate square as a product of two open intervals. -/
theorem Cover.flat_source (ht : A.TopMixing) : (B.flat Q ht).source = Q.core := by
  change Q.d.chart.source ∩ Q.d.chart ⁻¹' (ball Q.z.1 Q.r ×ˢ ball Q.z.2 Q.r) = _
  rw [ball_prod_same]
  rfl

/-- Flat labels.
Read the corresponding scaled coordinate. -/
theorem Cover.flat_label (ht : A.TopMixing) (a : Axis) (x : G.level 0) :
    a.label (B.flat Q ht x) = B.read Q a x := by
  cases a <;> rfl

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
