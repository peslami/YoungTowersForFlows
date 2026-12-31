module

public import Flows.Anosov.Sections.SectionRadial
public import Flows.Anosov.Sections.SectionRectangle

/-! # Initial comparison of lifted radii -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}

/-- A uniform comparison on lifts of short radii.
The chart and its center are fixed before choosing the endpoint. -/
theorem uniform_radial (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ x : ℝ, |x| < d → x ≠ 0 →
      ∃ γ : ℝ → M, A.UnstableSegment γ (1/3) (2/3) ∧
        (∀ t, γ t = A.fromCenter b (t*x,0)) ∧
        |x| ≤ 3 * (C * A.arcCoord γ (1/3) (2/3)) := by
  obtain ⟨K,hK⟩ := Relative.local_scale hb (b.symm 0) (b.map_target h₀)
  have hk := (b.symm.continuousAt h₀).eventually hK
  obtain ⟨e,he,he'⟩ := Metric.mem_nhds_iff.mp hk
  have hu : Tendsto (fun _ => (0:ℝ × ℝ)) (𝓝 (0:ℝ × ℝ)) (𝓝 0) := tendsto_const_nhds
  have ht : Tendsto (fun _ => (0:ℝ)) (𝓝 (0:ℝ × ℝ)) (𝓝 0) := tendsto_const_nhds
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp ((hb.inside h₀ hu tendsto_id ht).and
    (hb.close h₀ hu tendsto_id ht he))
  refine ⟨max 1 K,d,lt_max_of_lt_left zero_lt_one,hd,?_⟩
  intro x hx hn
  have hm : (x,(0:ℝ)) ∈ ball (0:ℝ × ℝ) d := by
    rw [mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (by rwa [Real.norm_eq_abs]) (by simpa using hd)
  obtain ⟨hi,hj⟩ := h hm
  exact radial_segment hb hn hi (fun t ht => (he' (hj t ht)).mono (le_max_right _ _))

/-- One parameter interval for both orientations. -/
theorem EndBand.middle {I : Set ℝ} {r : ℝ} (h : EndBand r I) (hr : 0 < r) :
    ∃ x : ℝ, |x| = 3*r ∧ ∀ t ∈ Icc (1/3:ℝ) (2/3), t*x ∈ I := by
  rcases h with rfl|rfl
  · refine ⟨-(3*r),by rw [abs_neg,abs_of_pos (by positivity)],?_⟩
    intro t ht
    constructor <;> nlinarith [ht.1,ht.2]
  refine ⟨3*r,abs_of_pos (by positivity),?_⟩
  intro t ht
  constructor <;> nlinarith [ht.1,ht.2]

/-- The initial unstable arc of Lemma 16.1.
Both bands contain a closed lifted subarc of exactly the prescribed length.
The length coefficient is fixed before the radius. -/
theorem initial_arc (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target) :
    ∃ δ a : ℝ, 0 < δ ∧ 0 < a ∧ ∀ r : ℝ, 0 < r → r ≤ a → ∀ I, EndBand r I →
      ∃ S, A.hasArcLength (δ*r) S ∧ S ⊆ (fun x => A.fromCenter b (x,0)) '' I := by
  obtain ⟨C,d,hC,hd,h⟩ := uniform_radial hb h₀
  refine ⟨1/C,d/4,by positivity,by positivity,?_⟩
  intro r hr hr' I hi
  obtain ⟨x,hx,hm⟩ := hi.middle hr
  obtain ⟨γ,hγ,hg,hw⟩ := h x (by linarith) (abs_pos.mp (by rw [hx]; positivity))
  have hl : 1/C*r ≤ A.arcCoord γ (1/3) (2/3) := by
    rw [div_mul_eq_mul_div,div_le_iff₀' hC]
    linarith
  obtain ⟨u,hu⟩ := hγ.parameters
  have hpos : 0 < 1/C*r := by positivity
  have hs := hγ.subarc hu le_rfl hl hpos
  rw [sub_zero] at hs
  refine ⟨_,hs,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨u t*x,hm _ (hu t ⟨ht.1,ht.2.trans hl⟩).1,(hg _).symm⟩

/-- Late avoidance on both lifted bands. -/
theorem late_bands (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target) :
    A.lateArcs b := by
  intro B hB
  obtain ⟨δ,a,hδ,ha,h⟩ := initial_arc hb h₀
  obtain ⟨T,hT,d,hd,h'⟩ := segment_avoidance hb
    (show disk b 0 ∈ b.source from b.map_target h₀) hB hδ
  refine ⟨T,min a d,hT,lt_min ha hd,?_⟩
  intro r hr hr' I hI
  obtain ⟨ha',hd'⟩ := le_min_iff.mp hr'
  obtain ⟨S,hS,hs⟩ := h r hr ha' I hI
  obtain ⟨q,hq,hq'⟩ := h' r hr hd' S hS
  obtain ⟨x,hx,rfl⟩ := hs hq
  exact ⟨x,hx,hq'⟩

/-- For Lemma 16.1. Rectangle with no returns from the indicated sides.
The two applications use the same center and opposite time directions. -/
theorem nonreturn_rectangle (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target)
    (hp : ∀ t, 0 < t → A.act t (disk b 0) ≠ disk b 0) :
    ∃ a > 0, ∀ r : ℝ, 0 < r → r ≤ a → ∃ l u d e : ℝ,
      let I := Icc l u
      let J := Icc d e
      let R := I ×ˢ J
      Icc (-r) r ×ˢ Icc (-r) r ⊆ R ∧ R ⊆ Icc (-2*r) (2*r) ×ˢ Icc (-2*r) (2*r) ∧
      (∀ z ∈ R, (z,(0:ℝ)) ∈ b.target) ∧
      (∀ z ∈ frontier I ×ˢ J, ∀ t : ℝ, 0 < t → A.act t (disk b z) ∉ disk b '' R) ∧
      (∀ z ∈ I ×ˢ frontier J, ∀ t : ℝ, t < 0 → A.act t (disk b z) ∉ disk b '' R) := by
  have h₁ : (0:Coordinates) ∈ (reverseBox b).target := by
    refine ⟨mem_univ _,?_⟩
    change reverseLabels.symm 0 ∈ b.target
    rwa [map_zero]
  exact rectangle_of_late_arcs hb h₀ hp (late_bands hb h₀) (late_bands (reverse_adapted hb) h₁)

end Flows.Anosov.Flow
