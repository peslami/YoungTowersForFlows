module

public import Flows.Anosov.Plante.PlantePlaneAtlas

/-! # Coordinate axes of the developed plane -/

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

/-- Correspondence of labels.
Use strict increase of the transverse scale. -/
theorem Cover.direction {Q : G.Square} (a : Axis) (hx : x ∈ Q.core) (hy : y ∈ Q.core) :
    Q.coord a x = Q.coord a y ↔ a.label (B.flat Q ht x) = a.label (B.flat Q ht y) := by
  rw [flat_label,flat_label]
  exact ⟨congrArg (B.scale Q a),(B.scale_strict ht Q a).injOn
    (Square.coord_mem a hx) (Square.coord_mem a hy)⟩

/-- Invariance of label equality.
Translations and sign changes preserve each label equation. -/
theorem Cover.same (a : Axis) (w v u : E) (s : Sign) :
    a.label w = a.label (w + Plane.flip s (v-u)) ↔ a.label u = a.label v := by
  have h (x y z : ℝ) (b : Bool) : x = x + mirror b (z-y) ↔ y = z := by
    cases b <;> simp [mirror,sub_eq_zero,eq_comm]
  cases a <;> exact h _ _ _ _

/-- Local axes of the development.
Compare nearby parameters in one signed chart. -/
theorem Cover.local_axes (p : Centered.Frame (G.level 0)) (u : E) :
    let π := (B.surface ht).develop p
    ∃ Q : G.Square, π u ∈ Q.core ∧
      ∀ᶠ v in 𝓝 u, π v ∈ Q.core ∧ ∀ a : Axis,
        Q.coord a (π u) = Q.coord a (π v) ↔ a.label u = a.label v := by
  let D := B.surface ht
  let x := D.develop p u
  let Q := B.selected ht x
  have hx : x ∈ Q.core := (B.flat_source Q ht) ▸ B.at_mem ht x
  refine ⟨Q,hx,?_⟩
  filter_upwards [D.dev_local p u, (D.dev_continuous p).continuousAt
    (Q.opened.mem_nhds hx), (sub_self_limit u)
      (ball_mem_nhds (0:E) D.pos)] with v hv hv' h
  refine ⟨hv',fun a => ?_⟩
  rw [B.direction ht a hx hv']
  change a.label (B.atPoint ht x x) = a.label (B.atPoint ht x (D.develop p v)) ↔ _
  rw [hv,D.tile_apply]
  have he := B.centered_eq ht (x := x) (u := Plane.flip (D.move u p).2 (v-u))
    (D.inside (D.move u p) h)
  exact (congrArg (fun w => a.label (B.atPoint ht x x) = a.label w) he).to_iff.trans
    (same a _ _ _ _)

end

/-- Development of a component.
Require open local parametrization with signed coincidences and specified axes. -/
structure Development (G : F.Integral) where
  π : E → G.level 0
  cont : Continuous π
  opened : IsOpenMap π
  image : range π = connectedComponent (π 0)
  injective : ∀ u, ∃ V ∈ 𝓝 u, InjOn π V
  signed : ∀ {u v}, π u = π v → ∃ s : Sign, ∀ t, π (u+t) = π (v+Plane.flip s t)
  axes : ∀ u, ∃ Q : G.Square, π u ∈ Q.core ∧
      ∀ᶠ v in 𝓝 u, π v ∈ Q.core ∧ ∀ a : Axis,
        Q.coord a (π u) = Q.coord a (π v) ↔ a.label u = a.label v

/-- Existence of a development.
Start the centered construction at a point of the given component. -/
theorem development (ht : A.TopMixing) (x : G.level 0) :
    ∃ D : G.Development, D.π 0 = x := by
  obtain ⟨B⟩ := Cover.exists_cover G
  let C := B.surface ht
  let p : Centered.Frame (G.level 0) := (x,Plane.unit)
  refine ⟨⟨C.develop p,C.dev_continuous p,C.dev_open p,?_,fun u =>
    ⟨_,ball_mem_nhds u C.pos,C.dev_injective p u⟩,fun h => C.coincidence h,
    B.local_axes ht p⟩,C.dev_zero p⟩
  rw [C.dev_zero,C.dev_range]

section
open Development
variable (D : G.Development)

/-- Independence of the transverse chart.
Compare both sets of labels at zero return time. -/
theorem Development.label (a : Axis) (d : G.Transverse) {u : E} (h : D.π u ∈ d.chart.source) :
    ∀ᶠ v in 𝓝 u, a.label (d.chart (D.π u)) = a.label (d.chart (D.π v)) ↔
      a.label u = a.label v := by
  obtain ⟨Q,hQ,hh⟩ := D.axes u
  have h₁ := d.local_label Q.d a 0 h (by rw [moveInt_zero]; exact hQ.1)
  have h₂ := Q.d.local_label d a 0 hQ.1 (by rw [moveInt_zero]; exact h)
  simp only [moveInt_zero] at h₁ h₂
  filter_upwards [hh,D.cont.continuousAt.eventually h₁,D.cont.continuousAt.eventually h₂]
    with v hv hv₁ hv₂
  exact (Iff.intro hv₁ hv₂).trans (hv.2 a)

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
