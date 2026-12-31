module

public import Flows.Anosov.Passages.PassageDiagonal

/-! # Separation of the horizontal coordinates -/

@[expose] public section
open Set Filter AffineMap
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b c : Chart M} {T : ℝ} {u v : Coordinates} {S : Set Coordinates}

/-- Constancy along a segment.
Integrate the vanishing directional derivative in a convex domain. -/
theorem segment_constant {F : Coordinates → ℝ} (hs : Convex ℝ S)
    (hu : u ∈ S) (hv : v ∈ S) (h : ∀ z ∈ S, DifferentiableAt ℝ F z ∧
      fderiv ℝ F z (v-u) = 0) : F u = F v := by
  have hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (F ∘ lineMap u v) 0 (Icc 0 1) t := by
    intro t ht
    obtain ⟨hd,he⟩ := h _ (hs.lineMap_mem hu hv ht)
    have hh := hd.hasFDerivAt.comp_hasDerivAt t hasDerivAt_lineMap
    rw [he] at hh
    exact hh.hasDerivWithinAt
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := (0:ℝ)) hg
    (fun _ _ => by simp)
  simpa [sub_eq_zero,eq_comm] using hh

/-- Separate dependence on the two labels.
Join points having a common coordinate by a straight segment. -/
theorem labels (hb : A.Adapted b) (hc : A.Adapted c)
    (hs : Convex ℝ S) (hd : S ⊆ domain A b c T) (hu : u ∈ S) (hv : v ∈ S) :
    (u.1.1 = v.1.1 → (flight A b c T u).1.1 = (flight A b c T v).1.1) ∧
    (u.1.2 = v.1.2 → (flight A b c T u).1.2 = (flight A b c T v).1.2) := by
  constructor
  · intro h
    apply segment_constant (F := fun z => (flight A b c T z).1.1) hs hu hv
    intro z hz
    have hf := (flight_diff hb hc (hd hz)).hasFDerivAt.fst.fst
    refine ⟨hf.differentiableAt,?_⟩
    rw [hf.fderiv]
    exact (diagonal hb hc (hd hz) (v-u)).1 (sub_eq_zero.mpr h.symm)
  intro h
  apply segment_constant (F := fun z => (flight A b c T z).1.2) hs hu hv
  intro z hz
  have hf := (flight_diff hb hc (hd hz)).hasFDerivAt.fst.snd
  refine ⟨hf.differentiableAt,?_⟩
  rw [hf.fderiv]
  exact (diagonal hb hc (hd hz) (v-u)).2 (sub_eq_zero.mpr h.symm)

end Flows.Anosov.Passage
