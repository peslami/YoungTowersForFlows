module

public import Flows.Anosov.Plante.PlantePlaneBasis

/-! # Lifting a component return -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral.Development
open Plane
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
variable (D : G.Development)

/-- Lifted return.
Choose a positive iterate preserving the image component and a lift to the plane. -/
structure Lift where
  n : ℕ
  positive : 0 < n
  H : E → E
  cont : Continuous H
  over : ∀ u, D.π (H u) = G.moveInt n (D.π u)

/-- Existence of a lift.
Lift a component return using the covering and simple connectivity of the plane. -/
theorem exists_lift : Nonempty D.Lift := by
  obtain ⟨k,hk,hs,_⟩ := component_return (D.π 0)
  let n := k.toNat
  have he : (n:ℤ) = k := Int.toNat_of_nonneg hk.le
  rw [← he,← D.image] at hs
  let f : C(E,range D.π) :=
    ⟨fun u => ⟨G.moveInt n (D.π u),hs (mem_range_self _)⟩,
      ((G.moveInt_continuous n).comp D.cont).subtype_mk _⟩
  obtain ⟨w,hw⟩ := D.quotient.surjective (f 0)
  obtain ⟨H,⟨_,hH⟩,_⟩ := D.covers.existsUnique_continuousMap_lifts f 0 w hw
  exact ⟨n,by omega,H,H.continuous,fun u => congrArg Subtype.val (congrFun hH u)⟩

section
open Lift
variable {D} (L : D.Lift)

/-- Difference at two translates.
Equal projections have equal return images. -/
theorem Lift.diff (u : E) (v : D.periods) : L.H (u+v.val) - L.H u ∈ D.periods := by
  rw [← D.fiber,L.over,L.over,v.property u]

/-- Independence of the base point.
A continuous period difference on the plane is constant. -/
theorem Lift.change (u : E) (v : D.periods) :
    L.H (u+v.val) - L.H u = L.H v.val - L.H 0 := by
  let f := fun x => (⟨_,L.diff x v⟩ : D.periods)
  have hc : Continuous f :=
    ((L.cont.comp (continuous_id.add continuous_const)).sub L.cont).subtype_mk _
  have h := ((IsLocallyConstant.iff_continuous f).mpr hc).apply_eq_of_preconnectedSpace u 0
  have he := congrArg Subtype.val h
  change L.H (u+v.val) - L.H u = L.H (0+v.val) - L.H 0 at he
  rwa [zero_add] at he

/-- Induced period endomorphism.
Evaluate period differences at the origin. -/
def Lift.action : D.periods →+ D.periods where
  toFun v := ⟨L.H v.val - L.H 0,by simpa using L.diff 0 v⟩
  map_zero' := Subtype.ext (sub_self _)
  map_add' v w := by
    apply Subtype.ext
    change L.H (v.val+w.val) - L.H 0 = L.H v.val - L.H 0 + (L.H w.val - L.H 0)
    rw [← L.change v.val w]
    abel

/-- Equivariance under translation.
Use independence of the base point. -/
theorem Lift.translate (u : E) (v : D.periods) :
    L.H (u+v.val) = L.H u + (L.action v).val := by
  change L.H (u+v.val) = L.H u + (L.H v.val - L.H 0)
  rw [← L.change u v,add_sub_cancel]

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral.Development
