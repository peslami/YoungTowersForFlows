module

public import Flows.Anosov.Plante.PlanteScale

/-! # Transverse scale as a coordinate -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral} {a : Axis}
    {Q : G.Square} {x y z : G.level 0} {s t : ℝ}

section
open Cover
variable (B : G.Cover)

/-- Continuity on the open interval.
Project a neighborhood with small mass to the label interval. -/
theorem Cover.scale_continuous (ht : t ∈ Q.width a) : ContinuousAt (B.scale Q a) t := by
  obtain ⟨x,hx,rfl⟩ := Square.realizes ht
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨U,hU,hm⟩ := B.thin a (Q.core_sub hx) hε
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (Q.projects a hx hU)
  refine ⟨δ,hδ,fun s h => ?_⟩
  rw [B.scale_dist]
  refine lt_of_le_of_lt (B.projection Q a ?_) hm
  rintro _ ⟨y,⟨_,hy⟩,rfl⟩
  exact hs ((convex_ball _ _).ordConnected.uIcc_subset (mem_ball.mpr h)
    (mem_ball_self hδ) hy)

/-- Strict increase under mixing.
Apply full support inside each nonempty open subinterval. -/
theorem Cover.scale_strict (ht : A.TopMixing) (Q : G.Square) (a : Axis) :
    StrictMonoOn (B.scale Q a) (Q.width a) := by
  intro s hs t ht' he
  obtain ⟨u,hu,hv⟩ := exists_between he
  have hu' : u ∈ Q.width a :=
    (convex_ball _ _).ordConnected.out hs ht' ⟨hu.le,hv.le⟩
  obtain ⟨x,hx,hq⟩ := Square.realizes hu'
  apply sub_pos.mp
  rw [B.increment Q a he.le]
  apply B.full_support a ht x Q hx
  apply Q.continuous a (Q.core_sub hx)
  rw [hq]
  exact Icc_mem_nhds hu hv

/-- Openness on intervals.
Use strict increase and the intermediate value theorem locally. -/
theorem Cover.open_subinterval {f : ℝ → ℝ} {I : Set ℝ} (hi : IsOpen I)
    (hf : ContinuousOn f I) (hm : StrictMonoOn f I) :
    IsOpenMap (I.domRestrict f) := by
  intro S hs
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have h := (hi.isOpenMap_subtype_val _ hs).mem_nhds (mem_image_of_mem Subtype.val hx)
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp h
  rw [Real.closedBall_eq_Icc] at hd
  have hj := hd.trans (show Subtype.val '' S ⊆ I by
    rintro _ ⟨y,_,rfl⟩; exact y.property)
  have h₁ : x.val - δ < x.val := by linarith
  have h₂ : x.val < x.val + δ := by linarith
  have h₃ := h₁.le.trans h₂.le
  refine mem_of_superset (Icc_mem_nhds
    (hm (hj (left_mem_Icc.mpr h₃)) x.property h₁)
    (hm x.property (hj (right_mem_Icc.mpr h₃)) h₂)) ?_
  refine (intermediate_value_Icc h₃ (hf.mono hj)).trans ?_
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨z,hz,rfl⟩ := hd hy
  exact ⟨z,hz,rfl⟩

/-- Change of transverse coordinate.
Use the scale as an open partial homeomorphism. -/
def Cover.axis_chart (ht : A.TopMixing) (Q : G.Square) (a : Axis) :
    OpenPartialHomeomorph ℝ ℝ :=
  let hc : ContinuousOn (B.scale Q a) (Q.width a) :=
    fun _ h => (B.scale_continuous h).continuousWithinAt
  let hm := B.scale_strict ht Q a
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hm.injOn.toPartialEquiv _ _) hc (open_subinterval isOpen_ball hc hm) isOpen_ball

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
