module

public import Flows.Anosov.Plante.PlanteLeaves

/-! # Endpoints and discrepancies of marked labels -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {a : Axis} {x y z : G.level 0}

section
open Square
variable (P Q : G.Square)

/-- Two endpoints.
Take both extremities of the central plaque. -/
def Square.ends (a : Axis) : Set (G.level 0) :=
  {P.segment a (a.along P.z-P.r),P.segment a (a.along P.z+P.r)}

/-- Identification of an endpoint.
Use the extreme longitudinal coordinate and the central label. -/
theorem Square.endpoint (a : Axis) (hx : x ∈ P.d.chart.source)
    (hh : P.coord a x = a.label P.z)
    (ht : P.longitudinal a x = a.along P.z-P.r ∨
      P.longitudinal a x = a.along P.z+P.r) : x ∈ P.ends a := by
  have he : P.segment a (P.longitudinal a x) = x := by
    unfold segment longitudinal
    rw [← hh,coord,a.pair_eq]
    exact P.d.chart.left_inv hx
  rcases ht with h|h <;> rw [h] at he
  · exact Or.inl he.symm
  exact Or.inr he.symm

/-- Crossing an endpoint.
Apply connectedness to the longitudinal coordinate of a set meeting and leaving the segment. -/
theorem Square.crosses_end (a : Axis) {S : Set (G.level 0)} (hs : IsPreconnected S)
    (hd : S ⊆ P.d.chart.source) (hc : ∀ z ∈ S, P.coord a z = a.label P.z)
    (hx : x ∈ S) (hy : y ∈ S) (hx' : x ∈ P.plaque a) (hy' : y ∉ P.plaque a) :
    ∃ z ∈ S, z ∈ P.ends a := by
  have h : ContinuousOn (P.longitudinal a) S :=
    a.along_continuous.comp_continuousOn (P.d.chart.continuousOn.mono hd)
  have h₁ := (P.both a hx'.1).1
  have h₂ : P.longitudinal a y ∉ closedBall (a.along P.z) P.r :=
    fun h => hy' (P.plaque_of a (hd hy) h (hc y hy))
  rw [Real.closedBall_eq_Icc] at h₁ h₂
  rcases not_and_or.mp (show ¬(_ ∧ _) from h₂) with h₃|h₃
  · obtain ⟨z,hz,he⟩ := hs.intermediate_value hy hx h
      (show a.along P.z-P.r ∈ Icc _ _ from ⟨(lt_of_not_ge h₃).le,h₁.1⟩)
    exact ⟨z,hz,P.endpoint a (hd hz) (hc z hz) (Or.inl he)⟩
  obtain ⟨z,hz,he⟩ := hs.intermediate_value hx hy h
    (show a.along P.z+P.r ∈ Icc _ _ from ⟨h₁.2,(lt_of_not_ge h₃).le⟩)
  exact ⟨z,hz,P.endpoint a (hd hz) (hc z hz) (Or.inr he)⟩

/-- Discrepancy on a plaque.
An image containing marked and unmarked points crosses an endpoint. -/
theorem Square.discrepancy (a : Axis) :
    ∀ᶠ n in atTop, ∀ x ∈ Q.region, x ∈ P.pre a n →
      ∀ y ∈ Q.fiber a x, y ∉ P.pre a n →
        ∃ z ∈ Q.fiber a x, G.moveInt (a.step n) z ∈ P.ends a := by
  filter_upwards [P.stays Q a] with n hn x hx hp y hy hq
  let f := G.moveInt (a.step n)
  have hs : IsPreconnected (f '' Q.fiber a x) :=
    (Q.preconnected a hx).image f (G.moveInt_continuous _).continuousOn
  have h : ∀ z ∈ f '' Q.fiber a x, P.coord a z = a.label P.z := by
    rintro _ ⟨z,hz,rfl⟩
    exact (P.constant Q a n hx hz (hn x hx hp)).symm.trans hp.2
  obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := P.crosses_end a hs (hn x hx hp).image_subset h
    (mem_image_of_mem f (show x ∈ Q.fiber a x from ⟨hx,rfl⟩))
    (mem_image_of_mem f hy) hp hq
  exact ⟨z,hz,he⟩

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
