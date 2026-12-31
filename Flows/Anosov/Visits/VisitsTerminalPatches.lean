module

public import Flows.Anosov.Visits.VisitsCompactOrigins

/-! # Uniform terminal neighborhoods -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} (R : Heights A b)

/-- Terminal neighborhood.
Specify a rectangle in strong coordinates inside the adapted chart. -/
structure Patch where
  center : Coordinates
  labels : center.1 ∈ R.I ×ˢ R.J
  N : Heights.Neighborhood A b center.1 1
  r : ℝ
  pos : 0 < r
  small : r ≤ N.ρ
  inside : ∀ w ∈ ball center r, w.1 ∈ R.I ×ˢ R.J →
    shiftHeight (Function.uncurry R.u) w ∈ b.target

/-- Neighborhood at one point.
Choose a common transverse radius and time radius. -/
theorem single_patch (hs : IsCompact (R.I ×ˢ R.J)) (z : Coordinates)
    (hz : z.1 ∈ R.I ×ˢ R.J) (ht : shiftHeight (Function.uncurry R.u) z ∈ b.target) :
    ∃ P : Patch R, z ∈ ball P.center P.r := by
  obtain ⟨N⟩ := Heights.neighborhood R.adapted (R.target _ hz) zero_lt_one
  have hc := (continuous_shifts R hs).1 z ⟨hz,mem_univ _⟩
  obtain ⟨ε,he,hs'⟩ := Metric.mem_nhdsWithin_iff.mp (hc (b.open_target.mem_nhds ht))
  have hp := lt_min he N.radius
  exact ⟨⟨z,hz,N,_,hp,min_le_right _ _,fun _ h hw =>
    hs' ⟨ball_subset_ball (min_le_left _ _) h,hw,mem_univ _⟩⟩,mem_ball_self hp⟩

/-- Uniform terminal radius.
Use a finite subcover of the prescribed compact set. -/
theorem terminal_patches (hs : IsCompact (R.I ×ˢ R.J)) {K : Set Coordinates}
    (hk : IsCompact K) (ht : K ⊆ b.target) (hl : MapsTo Prod.fst K (R.I ×ˢ R.J)) :
    ∃ s : Finset (Patch R), ∃ δ > 0, ∀ z ∈ K, ∃ P ∈ s,
      ball (shiftHeight (-Function.uncurry R.u) z) δ ⊆ ball P.center P.r := by
  classical
  let E := shiftHeight (-Function.uncurry R.u) '' K
  have he : IsCompact E :=
    hk.image_of_continuousOn ((continuous_shifts R hs).2.mono fun _ h => ⟨hl h,mem_univ _⟩)
  let U := fun P : Patch R => ball P.center P.r
  have hu : E ⊆ ⋃ P, U P := by
    rintro _ ⟨z,hz,rfl⟩
    apply mem_iUnion.mpr
    apply single_patch R hs (shiftHeight (-Function.uncurry R.u) z) (show z.1 ∈ R.I ×ˢ R.J from hl hz)
    simpa [shiftHeight] using ht hz
  obtain ⟨s,hs'⟩ := he.elim_finite_subcover U (fun _ => isOpen_ball) hu
  have h : E ⊆ ⋃ P : s, U P.val := by
    intro z hz
    obtain ⟨P,hP,hz'⟩ := mem_iUnion₂.mp (hs' hz)
    exact mem_iUnion.mpr ⟨⟨P,hP⟩,hz'⟩
  obtain ⟨δ,hd,h'⟩ := lebesgue_number_lemma_of_metric he (fun _ => isOpen_ball) h
  refine ⟨s,δ,hd,?_⟩
  intro z hz
  obtain ⟨P,hP⟩ := h' _ (mem_image_of_mem _ hz)
  exact ⟨P.val,P.property,hP⟩

end Flows.Anosov.Visits
