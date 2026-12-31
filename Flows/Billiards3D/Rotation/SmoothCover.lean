import Flows.Billiards3D.Rotation.SmoothGlue

/-! # Compactly supported tests with controlled angular derivatives -/

open Billiard3D MeasureTheory Set Filter Metric
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Smoothing
open Rotation
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {K : Set J} {M : ℝ} {φ : J → ℝ}

/-- Finite gluing. -/
theorem finite_cover {ι : Type*} {U : ι → Set J} (hp : ∀ i, Nonempty (Patch K φ M (U i)))
    (s : Finset ι) : Good K φ M (⋃ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty]
    refine fun ε _ => ⟨0,contDiff_const,HasCompactSupport.zero,?_,by simp⟩
    intro x _
    simp [FlatAt]
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hp i).some.glue ih

/-- Smooth approximation on the retained set.
The error in the angular bound can be made arbitrarily small,
even when the size of the neighborhoods depends on the state. -/
theorem smooth_test (hk : IsCompact K) (hm : 0 ≤ M) (hl : LocalBound K φ M)
    (hi : ∀ x ∈ K, ∃ r > 0, InjOn (chart x.2) (K ∩ ball x r))
    {ε : ℝ} (he : 0 < ε) :
    ∃ H : J → ℝ, ContDiff ℝ 1 H ∧ HasCompactSupport H ∧ (∀ x ∈ K, FlatAt H x) ∧
      ∀ x ∈ K, |φ x - H x| ≤ ε ∧ ∀ a, |angularTest H x a| ≤ (M+ε)*‖a‖ := by
  choose U ho hu hp using fun x : K => patch_cover hk hm hl hi x x.property
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩)
  obtain ⟨H,hH,hc,hf,h⟩ := finite_cover hp s ε he
  exact ⟨H,hH,hc,hf,fun x hx => h x hx (hs hx)⟩

end Flows.Billiards3D.Front.Smoothing
