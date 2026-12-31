module

public import Flows.Anosov.Plante.PlanteFlat

/-! # Compatibility of the flat charts -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {x y z : G.level 0}
section
open Cover
variable (B : G.Cover) {Q R : G.Square}

/-- Local distance inequality.
Compare masses on a connected rectangle whose labels stay between those of the endpoints. -/
theorem Cover.read_le (a : Axis) (hx : x ∈ Q.core) (hr : x ∈ R.core) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V,
      dist (B.read R a y) (B.read R a z) ≤ dist (B.read Q a y) (B.read Q a z) := by
  obtain ⟨W,hw,hh⟩ := Q.d.local_pairs R.d a 0 hx.1 (by rw [moveInt_zero]; exact hr.1)
  simp only [moveInt_zero] at hh
  obtain ⟨V,hV,h⟩ := Q.rectangle a hx (inter_mem hw
    (inter_mem (Q.opened.mem_nhds hx) (R.opened.mem_nhds hr)))
  refine ⟨V,hV,fun y hy z hz => ?_⟩
  obtain ⟨S,hS,h₁,h₂,hc,h₃⟩ := h _ hy _ hz
  have hm := B.change Q R a (U := S) (fun _ hs => Q.core_sub (hS hs).2.1)
    (fun _ hs _ ht => hh _ (hS hs).1 _ (hS ht).1)
  have ht : S ⊆ R.region := fun _ hs => R.core_sub (hS hs).2.2
  have hi := hc.image (R.coord a)
    (show ContinuousOn (R.coord a) S from
      fun _ hs => (R.continuous a (ht hs)).continuousWithinAt)
  unfold read
  rw [scale_dist,scale_dist]
  refine le_trans ?_ (hm.trans ?_)
  · apply B.projection
    rw [inter_eq_self_of_subset_right ht]
    rintro _ ⟨w,⟨_,hw⟩,rfl⟩
    exact hi.ordConnected.uIcc_subset (mem_image_of_mem _ h₁) (mem_image_of_mem _ h₂) hw
  exact B.monotone Q a h₃

/-- Local equality of distances.
Interchange the squares to obtain the opposite bound. -/
theorem Cover.read_eq (a : Axis) (hx : x ∈ Q.core) (hr : x ∈ R.core) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V,
      dist (B.read R a y) (B.read R a z) = dist (B.read Q a y) (B.read Q a z) := by
  obtain ⟨V,hV,h⟩ := B.read_le a hx hr
  obtain ⟨U,hU,h'⟩ := B.read_le a hr hx
  exact ⟨_,inter_mem hV hU,fun y hy z hz =>
    le_antisymm (h y hy.1 z hz.1) (h' y hy.2 z hz.2)⟩

/-- Preservation of both coordinate distances.
Intersect the neighborhoods for the stable and unstable directions. -/
theorem Cover.axis_distance (ht : A.TopMixing)
    (hx : x ∈ (B.flat Q ht).source) (hr : x ∈ (B.flat R ht).source) :
    ∃ V ∈ 𝓝 x, ∀ a : Axis, ∀ y ∈ V, ∀ z ∈ V,
      dist (a.label (B.flat R ht y)) (a.label (B.flat R ht z)) =
        dist (a.label (B.flat Q ht y)) (a.label (B.flat Q ht z)) := by
  rw [flat_source] at hx hr
  obtain ⟨V,hV,h⟩ := B.read_eq .stable hx hr
  obtain ⟨U,hU,h'⟩ := B.read_eq .unstable hx hr
  refine ⟨_,inter_mem hV hU,fun a y hy z hz => ?_⟩
  simp only [flat_label]
  cases a
  · exact h _ hy.1 _ hz.1
  exact h' _ hy.2 _ hz.2

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
