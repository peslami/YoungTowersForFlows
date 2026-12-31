module

public import Flows.Anosov.Plante.PlanteFull

/-! # Transverse coordinates defined by mass -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral} {a : Axis}
    {Q : G.Square} {x y z : G.level 0} {s t : ℝ}

section
open Square

/-- Open range of labels.
Use the transverse interval of the open square. -/
def Square.width (Q : G.Square) (a : Axis) := ball (a.label Q.z) Q.r

/-- Interior labels.
Project the bounds of the open square. -/
theorem Square.coord_mem (a : Axis) (hx : x ∈ Q.core) : Q.coord a x ∈ Q.width a := by
  have h : dist (Q.d.chart x) Q.z < Q.r := mem_ball.mp hx.2
  rw [a.metric,max_lt_iff] at h
  exact mem_ball.mpr h.2

/-- Realization of labels.
Hold the longitudinal coordinate of the center fixed. -/
theorem Square.realizes (ht : t ∈ Q.width a) : ∃ x ∈ Q.core, Q.coord a x = t := by
  let u := a.pair (a.along Q.z) t
  have hu : u ∈ ball Q.z Q.r := by
    unfold u
    rw [mem_ball,a.metric,a.pair_along,a.pair_label,dist_self,max_lt_iff]
    exact ⟨Q.pos,mem_ball.mp ht⟩
  have h := Q.inside (ball_subset_closedBall hu)
  refine ⟨Q.d.chart.symm u,⟨Q.d.chart.map_target h,?_⟩,?_⟩
  · change Q.d.chart (Q.d.chart.symm u) ∈ ball Q.z Q.r
    rwa [Q.d.chart.right_inv h]
  rw [coord,Q.d.chart.right_inv h]
  exact a.pair_label _ _

end

section
open Cover
variable (B : G.Cover) (Q : G.Square) (a : Axis)

/-- Transverse scale.
Take the mass below the given label. -/
def Cover.scale (t : ℝ) := B.mass Q a (Q.coord a ⁻¹' Iic t)

/-- Reading of a point.
Evaluate the transverse scale at its label. -/
def Cover.read (x : G.level 0) := B.scale Q a (Q.coord a x)

/-- Monotonicity of the scale.
Increase the set of allowed labels. -/
theorem Cover.monotone_scale : Monotone (B.scale Q a) :=
  fun _ _ he => B.monotone Q a (preimage_mono (Iic_subset_Iic.mpr he))

/-- Increments of the scale.
Use additivity and zero mass of single labels. -/
theorem Cover.increment (h : s ≤ t) :
    B.scale Q a t - B.scale Q a s = B.mass Q a (Q.coord a ⁻¹' Icc s t) := by
  let f := Q.coord a
  have hd : Disjoint (f '' (Q.region ∩ f ⁻¹' Iic s)) (f '' (Q.region ∩ f ⁻¹' Ioc s t)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,⟨_,hx⟩,rfl⟩ ⟨y,⟨_,hy⟩,he⟩
    exact hy.1.not_ge (he.trans_le hx)
  have hs : Icc s t ⊆ {s} ∪ Ioc s t := by
    intro u hu
    exact hu.1.eq_or_lt.imp Eq.symm fun he => ⟨he,hu.2⟩
  have he : B.mass Q a (f ⁻¹' Ioc s t) = B.mass Q a (f ⁻¹' Icc s t) := by
    refine le_antisymm (B.monotone Q a (preimage_mono Ioc_subset_Icc_self)) ?_
    refine (B.monotone Q a (preimage_mono hs)).trans ?_
    rw [preimage_union]
    refine (B.subadditive Q a).trans ?_
    rw [B.singleton Q a s,zero_add]
  change B.mass Q a (f ⁻¹' Iic t) - B.mass Q a (f ⁻¹' Iic s) = _
  rw [← Iic_union_Ioc_eq_Iic h,preimage_union,B.additive Q a hd,
    add_sub_cancel_left,he]

/-- Distance formula.
Take the mass between the unordered endpoint labels. -/
theorem Cover.scale_dist (s t : ℝ) :
    dist (B.scale Q a s) (B.scale Q a t) = B.mass Q a (Q.coord a ⁻¹' uIcc s t) := by
  rcases le_total s t with h|h
  · rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (B.monotone_scale Q a h)),
      uIcc_of_le h,B.increment Q a h]
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (B.monotone_scale Q a h)),
    uIcc_of_ge h,B.increment Q a h]

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
