module

public import Flows.Anosov.Plante.PlanteLaws

/-! # Local bounds on transverse mass -/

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

/-- Projection of a neighborhood.
Vary the transverse coordinate through an interior point. -/
theorem Square.projects (Q : G.Square) (a : Axis) (hx : x ∈ Q.core)
    {U : Set (G.level 0)} (hu : U ∈ 𝓝 x) :
    Q.coord a '' (Q.region ∩ U) ∈ 𝓝 (Q.coord a x) := by
  let f := fun t => a.pair (Q.longitudinal a x) t
  have hf : Continuous f := by
    cases a
    · exact continuous_id.prodMk continuous_const
    exact continuous_const.prodMk continuous_id
  have he : f (Q.coord a x) = Q.d.chart x := a.pair_eq _
  have ht : Tendsto f (𝓝 (Q.coord a x)) (𝓝 (Q.d.chart x)) := by
    simpa only [he] using hf.tendsto (Q.coord a x)
  have hd := Q.d.chart.map_source hx.1
  have hp : Tendsto (Q.d.chart.symm ∘ f) (𝓝 (Q.coord a x)) (𝓝 x) := by
    simpa only [Q.d.chart.left_inv hx.1] using
      (Q.d.chart.symm.continuousAt hd).tendsto.comp ht
  filter_upwards [ht (Q.d.chart.open_target.mem_nhds hd),
    hp (inter_mem (Q.opened.mem_nhds hx) hu)] with t h₁ h₂
  refine ⟨_,⟨Q.core_sub h₂.1,h₂.2⟩,?_⟩
  change a.label (Q.d.chart (Q.d.chart.symm (f t))) = t
  rw [Q.d.chart.right_inv h₁]
  exact a.pair_label _ _

end

section
open Cover
variable {B : G.Cover} {p : ℝ → Prop} {Q R : G.Square}

/-- Local mass condition.
Test the mass in each square and every neighborhood of the point. -/
def Cover.LocalMass (B : G.Cover) (a : Axis) (p : ℝ → Prop) (x : G.level 0) :=
  ∀ Q : G.Square, x ∈ Q.core → ∀ U ∈ 𝓝 x, p (B.mass Q a U)

/-- Transfer from one square.
Use local comparison of labels on overlaps. -/
theorem Cover.local_of_square (hp : Monotone p) (hx : x ∈ Q.region)
    (h : ∀ U ∈ 𝓝 x, p (B.mass Q a U)) : B.LocalMass a p x := by
  intro R hr U hu
  obtain ⟨V,hV,hh⟩ := R.d.local_pairs Q.d a 0 hr.1 (by rw [moveInt_zero]; exact hx.1)
  simp only [moveInt_zero] at hh
  let W := V ∩ R.core ∩ U
  have hw : W ∈ 𝓝 x := inter_mem (inter_mem hV (R.opened.mem_nhds hr)) hu
  have hm := B.change R Q a (U := W) (fun _ h => R.core_sub h.1.2)
    (fun _ h₁ _ h₂ => hh _ h₁.1.1 _ h₂.1.1)
  exact (hp (hm.trans (B.monotone R a inter_subset_right))) (h W hw)

/-- Propagation along a plaque.
Use the neighborhood obtained by transverse projection. -/
theorem Cover.LocalMass.same (h : B.LocalMass a p x) (hp : Monotone p)
    (hx : x ∈ Q.core) (hy : y ∈ Q.core) (he : Q.coord a x = Q.coord a y) :
    B.LocalMass a p y := by
  apply local_of_square hp (Q.core_sub hy)
  intro U hu
  let S := Q.coord a '' (Q.region ∩ U)
  have hs : S ∈ 𝓝 (Q.coord a x) := he.symm ▸ Q.projects a hy hu
  have ht := h Q hx _ ((Q.continuous a (Q.core_sub hx)) hs)
  apply hp _ ht
  apply B.projection
  rintro _ ⟨z,⟨_,hz⟩,rfl⟩
  exact hz

/-- Closedness of a local condition.
A witnessing neighborhood persists at all sufficiently close points. -/
theorem Cover.local_closed (B : G.Cover) (a : Axis) (p : ℝ → Prop) :
    IsClosed {x | B.LocalMass a p x} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ¬ B.LocalMass a p x at hx
  unfold LocalMass at hx
  push Not at hx
  obtain ⟨Q,hQ,U,hU,h⟩ := hx
  filter_upwards [Q.opened.mem_nhds hQ,eventually_eventually_nhds.mpr hU] with y hy hv
  exact fun he => h (he Q hy U hv)

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
