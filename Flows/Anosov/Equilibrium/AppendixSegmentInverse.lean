module

public import Flows.Anosov.Equilibrium.AppendixLineCompletion

/-! # Inverting the arclength coordinate of a regular segment -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.UnstableSegment
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {a b : ℝ}

/-- Inverse on the interior.
Between the two length endpoints the inverse is continuous and has reciprocal derivative. -/
theorem inverse (h : A.UnstableSegment γ a b) :
    ∃ u : ℝ → ℝ, (∀ x ∈ Icc a b, u (A.arcCoord γ a x) = x) ∧
      ∀ t ∈ Ioo 0 (A.arcCoord γ a b), u t ∈ Ioo a b ∧ ContinuousAt u t ∧
        HasDerivAt u (A.arcSpeed γ (u t))⁻¹ t := by
  obtain ⟨u,hu⟩ := h.parameters
  have ha : A.arcCoord γ a a = 0 := by simp [arcCoord]
  have hi (x) (hx : x ∈ Icc a b) : A.arcCoord γ a x ∈ Icc 0 (A.arcCoord γ a b) :=
    ⟨ha ▸ h.coord_strict.monotoneOn (left_mem_Icc.mpr h.lt.le) hx hx.1,
      h.coord_strict.monotoneOn hx (right_mem_Icc.mpr h.lt.le) hx.2⟩
  have he (x) (hx : x ∈ Icc a b) : u (A.arcCoord γ a x) = x :=
    h.coord_strict.injOn (hu _ (hi x hx)).1 hx (hu _ (hi x hx)).2
  have hm : StrictMonoOn u (Icc 0 (A.arcCoord γ a b)) := by
    intro x hx y hy hxy
    rw [← h.coord_strict.lt_iff_lt (hu _ hx).1 (hu _ hy).1,(hu _ hx).2,(hu _ hy).2]
    exact hxy
  refine ⟨u,he,?_⟩
  intro t ht
  obtain ⟨hz,hz'⟩ := hu t (Ioo_subset_Icc_self ht)
  have hh : u t ∈ Ioo a b := by
    rw [mem_Ioo,← h.coord_strict.lt_iff_lt (left_mem_Icc.mpr h.lt.le) hz,
      ← h.coord_strict.lt_iff_lt hz (right_mem_Icc.mpr h.lt.le),ha,hz']
    exact ht
  have hs := Icc_mem_nhds ht.1 ht.2
  have hc := hm.continuousAt_of_image_mem_nhds hs
    (mem_of_superset (Icc_mem_nhds hh.1 hh.2) (fun z hz => ⟨_,hi z hz,he z hz⟩))
  exact ⟨hh,hc,HasDerivAt.of_local_left_inverse hc (h.coord_deriv hh)
    (h.positive _ hz).ne' (Filter.eventually_of_mem hs fun _ hx => (hu _ hx).2)⟩

/-- Regular inverse.
Continuity of the speed gives continuity of the inverse derivative. -/
theorem inverse_regular (h : A.UnstableSegment γ a b) :
    ∃ u : ℝ → ℝ, (∀ x ∈ Icc a b, u (A.arcCoord γ a x) = x) ∧
      ∀ t ∈ Ioo 0 (A.arcCoord γ a b), u t ∈ Ioo a b ∧ ContDiffAt ℝ 1 u t ∧
        HasDerivAt u (A.arcSpeed γ (u t))⁻¹ t := by
  obtain ⟨u,he,g⟩ := h.inverse
  let S := Ioo 0 (A.arcCoord γ a b)
  have hu : UniqueDiffOn ℝ S := isOpen_Ioo.uniqueDiffOn
  have hf : ContinuousOn (A.arcSpeed γ ∘ u) S := h.speed_continuous.comp
    (fun _ hz => (g _ hz).2.1.continuousWithinAt) (fun _ hz => Ioo_subset_Icc_self (g _ hz).1)
  have hc : ContDiffOn ℝ 1 u S := by
    rw [contDiffOn_one_iff_derivWithin hu]
    refine ⟨fun _ hz => (g _ hz).2.2.differentiableAt.differentiableWithinAt,?_⟩
    exact (hf.inv₀ (fun _ hz => (h.positive _ (Ioo_subset_Icc_self (g _ hz).1)).ne')).congr
      fun z hz => (g _ hz).2.2.hasDerivWithinAt.derivWithin (hu z hz)
  exact ⟨u,he,fun _ hz => ⟨(g _ hz).1,hc.contDiffAt (isOpen_Ioo.mem_nhds hz),(g _ hz).2.2⟩⟩

end Flows.Anosov.Flow.UnstableSegment
