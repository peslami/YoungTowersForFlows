module

public import Flows.Anosov.Sections.SectionFromPlaques

/-! # Full support from the transverse products -/

@[expose] public section
open Set Metric MeasureTheory Filter Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov
open Flow Relative Transverse Passage Visits Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {U : Passage.Box A}

/-- Mass near the disk center.
Restrict both transverse coordinates and height to the same open interval. -/
theorem mass_center (B : MeasuredBox μ U) {S : Set M}
    (hs : S ∈ 𝓝 (disk U.b 0)) : 0 < μ S := by
  have h₀ : (0:Coordinates) ∈ U.b.target :=
    U.outer (mem_closedBall_self (by linarith [U.pos]))
  have hn : U.b.target ∩ U.b.symm ⁻¹' S ∈ 𝓝 (0:Coordinates) :=
    inter_mem (U.b.open_target.mem_nhds h₀) (U.b.continuousAt_symm h₀ hs)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hn
  let D := ball (0:ℝ) (min r U.r)
  have hd : MeasurableSet D := measurableSet_ball
  have hi : D ⊆ labels U := (ball_subset_ball (min_le_right _ _)).trans (inner_labels U)
  have ho : OrdConnected D := convex_iff_ordConnected.mp (convex_ball _ _)
  have hp : (interior D).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (ball_mem_nhds _ (lt_min hr U.pos))⟩
  have hh : (D ×ˢ D) ×ˢ D ⊆ U.b.target ∩ U.b.symm ⁻¹' S := by
    intro z hz
    apply h
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq]
    have g : D ⊆ ball (0:ℝ) r := ball_subset_ball (min_le_left _ _)
    exact max_lt (max_lt (g hz.1.1) (g hz.1.2)) (g hz.2)
  let _ := B.first
  let _ := B.second
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := B.horizontal
  obtain ⟨_,_,_,_,_,_,_,_,k⟩ := B.vertical
  have hm := (mul_pos B.density.lower (mul_pos (g D D ho ho Subset.rfl hi hp).1
    (k D D ho ho Subset.rfl hi hp).1)).trans_le (B.density.rectangle hi hi hd hd).1
  refine lt_of_lt_of_le ?_ (measure_mono (image_subset_iff.mpr (hh.trans inter_subset_right)))
  rw [B.inside _ (hh.trans inter_subset_left) ((hd.prod hd).prod hd),Measure.prod_prod]
  exact ENNReal.mul_pos (ENNReal.toReal_pos_iff.mp hm).1.ne'
    (isOpen_ball.measure_ne_zero _ (hp.mono interior_subset))

namespace Equilibrium
variable [BorelSpace M] [IsFiniteMeasure μ] {φ : M → ℝ} {P : ℝ}
    {L : Measure ℝ → Measure ℝ → Set ℝ → Prop}

/-- Full support.
Use one measured box centered at a point of the given open set. -/
theorem LocalProducts.full_support (h : LocalProducts A μ φ P L)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) : Measure.IsOpenPosMeasure μ := by
  obtain ⟨ρ,hρ,hw⟩ := h.weighted hp
  obtain ⟨η,he,he',hu,hs⟩ := Normal.regular_lines A
  constructor
  rintro S hS ⟨p,hp⟩
  obtain ⟨U,hz,hr,_⟩ := marked_box p he he' hu hs ρ hρ
  obtain ⟨B,_⟩ := hw U hr
  exact (mass_center B (S := S) (by rw [hz]; exact hS.mem_nhds hp)).ne'

end Equilibrium
end Flows.Anosov
