module

public import Flows.Anosov.Passages.PassageTravelUniform

/-! # Total elapsed time of a passage -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Passage.Itinerary
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {n i : ℕ} {p : M} {u : ℝ × ℝ} (S : Itinerary A n)

/-- Labels in a step ball.
Use the actual point of the orbit above the two iterated coordinates. -/
theorem in_ball (hp : S.follows p) (hu : ((S.W 0).b p).1 = u) (hi : i < n) :
    (coord S.f i u.1,coord S.g i u.2) ∈ ball (S.center i).1 (S.radius i) := by
  have ht := mem_ball.mp (hp.2 i hi)
  rw [Prod.dist_eq,S.read hp hi.le,hu] at ht
  exact (max_lt_iff.mp ht).1

/-- Unit-time correction.
Subtract the final height from the initial height and add one. -/
theorem elapsed (hp : S.follows p) (hu : ((S.W 0).b p).1 = u) (hi : i < n) :
    S.a i (coord S.f i u.1,coord S.g i u.2) =
      1 + ((S.W i).b (A.act i p)).2 - ((S.W (i+1)).b (A.act (i+1:ℕ) p)).2 := by
  have h := S.time_eq hi (hp.2 i hi)
  rw [S.read hp hi.le,hu] at h
  simpa only [flight,Function.comp_apply,(S.W i).b.left_inv (hp.1 i hi.le).1,
    A.add,Nat.cast_succ,add_comm (1:ℝ) (i:ℝ)] using h

/-- Sum of the flight times.
Cancel the intermediate heights between consecutive steps. -/
theorem elapsed_sum (hp : S.follows p) (hu : ((S.W 0).b p).1 = u) (hi : i ≤ n) :
    ∑ j ∈ Finset.range i, S.a j (coord S.f j u.1,coord S.g j u.2) =
      i + ((S.W 0).b p).2 - ((S.W i).b (A.act i p)).2 := by
  induction i with
  | zero => simp [A.zero]
  | succ i ih =>
    rw [Finset.sum_range_succ,ih (Nat.le_of_succ_le hi),S.elapsed hp hu hi,Nat.cast_succ]
    ring

/-- Discrepancy from integer time.
Bound the initial and final heights in the closed boxes. -/
theorem elapsed_close (hp : S.follows p) (hu : ((S.W 0).b p).1 = u) (hi : i ≤ n) :
    |(∑ j ∈ Finset.range i, S.a j (coord S.f j u.1,coord S.g j u.2)) - i| ≤ 4 := by
  rw [S.elapsed_sum hp hu hi]
  have hm := abs_le.mp ((S.W i).in_disk (hp.1 i hi)).2
  have h₀ := abs_le.mp ((S.W 0).in_disk (S.start hp)).2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Flows.Anosov.Passage.Itinerary
