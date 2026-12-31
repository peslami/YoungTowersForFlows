module

public import Flows.Anosov.Plante.PlantePlaneLift

/-! # Coordinate lines under the lifted return -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
open Plane
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}

/-- Propagation on a coordinate line.
Use connectedness to extend an equivalence verified locally. -/
theorem Axis.extend_line (a : Axis) {R : E → E → Prop}
    (hr : ∀ x, R x x) (hs : ∀ {x y}, R x y → R y x)
    (ht : ∀ {x y z}, R x y → R y z → R x z)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, a.label x = a.label y → R x y)
    {u v : E} (he : a.label u = a.label v) : R u v := by
  let f := fun t : ℝ => u + t • (v-u)
  have hc : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hl (t : ℝ) : a.label (f t) = a.label u := by
    cases a <;> simp [Axis.label] at he <;> simp [f,Axis.label,he]
  have hk : IsLocallyConstant (fun t => R u (f t)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    filter_upwards [(hc.tendsto t).eventually (h _)] with r hh
    have htr := hh ((hl _).trans (hl _).symm)
    exact propext ⟨fun k => ht k (hs htr),fun k => ht k htr⟩
  have h' : R u (f 0) = R u (f 1) := hk.apply_eq_of_preconnectedSpace 0 1
  simpa [f] using (h' ▸ (show R u (f 0) from by simpa [f] using hr u) : R u (f 1))

section
open Development
variable {D : G.Development} {u v : E}

/-- Approach along an axis.
Extend local plaque contraction along a developed coordinate line. -/
theorem Development.approaches (D : G.Development) (a : Axis) (he : a.label u = a.label v) :
    Approaches a (D.π u) (D.π v) := by
  refine a.extend_line (R := fun x y => Approaches a (D.π x) (D.π y))
    (fun _ => Approaches.refl _ _) (fun h => h.symm) (fun h k => h.trans k) ?_ he
  intro x
  obtain ⟨Q,hx,hh⟩ := D.axes x
  filter_upwards [hh] with y hy h ε hε
  filter_upwards [Q.contract a hε] with n hn
  exact hn _ (Q.core_sub hx) _ (Q.core_sub hy.1) ((hy.2 a).mpr h)

section
open Lift
variable (L : D.Lift)

/-- Preservation of coordinate lines.
Apply the chart description of the lifted return locally and extend. -/
theorem Development.Lift.axis (a : Axis) (he : a.label u = a.label v) :
    a.label (L.H u) = a.label (L.H v) := by
  refine a.extend_line (R := fun x y => a.label (L.H x) = a.label (L.H y))
    (fun _ => rfl) (fun h => h.symm) (fun h k => h.trans k) ?_ he
  intro x
  obtain ⟨d,hd⟩ := G.transverse (D.π x)
  obtain ⟨e,he⟩ := G.transverse (D.π (L.H x))
  have h := d.local_label e a L.n hd (by rw [← L.over]; exact he)
  filter_upwards [D.label a d hd,(L.cont.tendsto x).eventually (D.label a e he),
    (D.cont.tendsto x).eventually h] with y h₁ h₂ h₃ hh
  apply h₂.mp
  rw [L.over,L.over]
  exact h₃ (h₁.mpr hh)

end
end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
