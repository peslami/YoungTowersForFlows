module

public import Flows.Anosov.Sections.SectionArcCoord

/-! # Subarcs of specified length -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {a b x y : ℝ}

/-- Unstable arcs of a prescribed length.
The same parametrized segment can be restricted repeatedly. -/
def hasArcLength (A : Flow M) (l : ℝ) (U : Set M) :=
  ∃ (γ : ℝ → M) (a b : ℝ), A.UnstableSegment γ a b ∧
    U = γ '' Icc a b ∧ A.arcCoord γ a b = l

/-- The selection argument uses compact nonempty sets. -/
theorem hasArcLength.compact {l : ℝ} {U : Set M} (h : A.hasArcLength l U) :
    IsCompact U ∧ U.Nonempty := by
  obtain ⟨γ,a,b,h,rfl,_⟩ := h
  exact ⟨isCompact_Icc.image_of_continuousOn
    (fun z hz => (h.smooth z hz).continuousAt.continuousWithinAt),
    (nonempty_Icc.mpr h.lt.le).image _⟩

namespace UnstableSegment

/-- The length coordinate covers the whole closed interval. -/
theorem parameters (h : A.UnstableSegment γ a b) :
    ∃ u : ℝ → ℝ, ∀ z ∈ Icc 0 (A.arcCoord γ a b),
      u z ∈ Icc a b ∧ A.arcCoord γ a (u z) = z := by
  have hh := intermediate_value_Icc h.lt.le h.coord_continuous
  have he : A.arcCoord γ a a = 0 := by simp [arcCoord]
  rw [he] at hh
  have g (z) (hz : z ∈ Icc 0 (A.arcCoord γ a b)) :
      ∃ s ∈ Icc a b, A.arcCoord γ a s = z := hh hz
  choose! u hu using g
  exact ⟨u,hu⟩

/-- Change of base point in the length coordinate. -/
theorem difference (h : A.UnstableSegment γ a b) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) :
    A.arcCoord γ a y - A.arcCoord γ a x = A.arcCoord γ x y := by
  have hi {z} (hz : z ∈ Icc a b) : IntervalIntegrable (A.arcSpeed γ) volume a z := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hz.1]
    exact h.speed_continuous.mono (Icc_subset_Icc le_rfl hz.2)
  exact intervalIntegral.integral_interval_sub_left (hi hy) (hi hx)

/-- Closed subarcs of exact length.
Only the inverse identity is needed for the chosen parameters. -/
theorem subarc (h : A.UnstableSegment γ a b) {u : ℝ → ℝ}
    (hu : ∀ z ∈ Icc 0 (A.arcCoord γ a b),
      u z ∈ Icc a b ∧ A.arcCoord γ a (u z) = z)
    (hx : 0 ≤ x) (hy : y ≤ A.arcCoord γ a b) (hlt : x < y) :
    A.hasArcLength (y-x) ((γ ∘ u) '' Icc x y) := by
  have hs : Icc x y ⊆ Icc 0 (A.arcCoord γ a b) := Icc_subset_Icc hx hy
  obtain ⟨hx',ex⟩ := hu x (hs (left_mem_Icc.mpr hlt.le))
  obtain ⟨hy',ey⟩ := hu y (hs (right_mem_Icc.mpr hlt.le))
  have hm := h.coord_strict
  have hl : u x < u y := (hm.lt_iff_lt hx' hy').mp (by rwa [ex,ey])
  have hi : Icc (u x) (u y) ⊆ Icc a b := Icc_subset_Icc hx'.1 hy'.2
  refine ⟨γ,u x,u y,⟨hl,fun _ hz => h.smooth _ (hi hz),fun _ hz => h.tangent _ (hi hz),
    fun _ hz => h.positive _ (hi hz)⟩,?_,?_⟩
  · rw [image_comp]
    apply congrArg (γ '' ·)
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨hw',ew⟩ := hu w (hs hw)
      exact ⟨(hm.le_iff_le hx' hw').mp (by rw [ex,ew]; exact hw.1),
        (hm.le_iff_le hw' hy').mp (by rw [ew,ey]; exact hw.2)⟩
    intro hz
    have hw : A.arcCoord γ a z ∈ Icc x y := by
      rw [← ex,← ey]
      exact ⟨hm.monotoneOn hx' (hi hz) hz.1,hm.monotoneOn (hi hz) hy' hz.2⟩
    obtain ⟨hw',ew⟩ := hu _ (hs hw)
    exact ⟨_,hw,hm.injOn hw' (hi hz) ew⟩
  rw [← h.difference hx' hy',ex,ey]

end UnstableSegment
end Flows.Anosov.Flow
