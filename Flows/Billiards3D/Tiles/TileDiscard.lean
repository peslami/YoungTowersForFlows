import Flows.Billiards3D.Tiles.TileSizes

/-! # TileDiscard -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {κ a β r : ℝ}

/-- Exact ratio of the four-dimensional cube
volume to the threshold in the test for discarded cubes. -/
theorem ratio (β : ℝ) (hr : 0 < r) :
    side β r ^ 4 = r^(-9*β) * (lower β r ^ 2 * width β r ^ 2) := by
  unfold side lower width
  rw [← Real.rpow_natCast _ 4,← Real.rpow_two,← Real.rpow_two,
    ← Real.rpow_mul hr.le,← Real.rpow_mul hr.le,← Real.rpow_mul hr.le,← Real.rpow_add hr,← Real.rpow_add hr]
  congr 1
  push_cast
  ring

/-- Count the discarded cubes by integrating over
their disjoint parts in the exceptional set. -/
theorem discarded {M ι : Type} [MeasurableSpace M] {μ : Measure M}
    [IsFiniteMeasure μ] [Fintype ι] {B : ι → Set M} {E : Set M}
    {C D ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hr : 0 < r)
    (hE : MeasurableSet E) (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hs : ∀ i, μ.real (B i) ≤ C * side β r ^ 4)
    (ht : ∀ i, ε * (lower β r ^ 2 * width β r ^ 2) ≤ μ.real (B i ∩ E))
    (hm : μ.real E ≤ D * r^(a/4)) :
    μ.real (⋃ i, B i) ≤ (C/ε)*D*r^(a/4-9*β) := by
  let L := C/ε*r^(-9*β)
  have hl : 0 ≤ L := by unfold L; positivity
  have hu (i : ι) : μ.real (B i) ≤ L * μ.real (B i ∩ E) := by
    refine (hs i).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ht i) hl))
    unfold L
    rw [ratio β hr]
    field_simp
  calc
    _ ≤ ∑ i, μ.real (B i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, L * μ.real (B i ∩ E) := Finset.sum_le_sum (fun i _ => hu i)
    _ = L * μ.real (⋃ i, B i ∩ E) := by
      rw [measureReal_iUnion_fintype (f := fun i => B i ∩ E)
        (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
        (fun i => (hB i).inter hE), Finset.mul_sum]
    _ ≤ L * (D * r^(a/4)) := mul_le_mul_of_nonneg_left
      ((measureReal_mono (iUnion_subset (fun _ => inter_subset_right))).trans hm) hl
    _ = _ := by unfold L; rw [sub_eq_add_neg, Real.rpow_add hr,neg_mul]; ac_rfl

end Flows.Billiards3D.Section.Tiles
