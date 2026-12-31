import Flows.Billiards3D.Towers.JoinCommon
import Flows.Billiards3D.Towers.JoinCocycle
import Flows.Billiards3D.Visits.VisitElapsed

/-! # Transport of the two alignment sums between section points -/

open Set Billiard3D MeasureTheory Filter
noncomputable section
namespace Flows.Billiards3D.Section.Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {w u w' u' : Orbit T} {n : ℕ}

/-- Flights do not depend on the choice of lift. -/
theorem length_return (hT : T.FiniteHorizon) {j : ℤ}
    (h : w'.point S 0 = w.point S j) (i : ℤ) : w'.length i = w.length (j+i) := by
  obtain ⟨v,hv⟩ := lift_unique hT (S := S) (h.trans (w.point_shift S j).symm)
  have hh : tshift v (w'.col i) = w.col (j+i) := congrFun hv i
  unfold length
  rw [← hh,Table.tau1_tshift]

/-- Either alignment changes by the difference of elapsed times.
For stable pairs use summability at departure. For unstable pairs use it at arrival. -/
theorem transport (hT : T.FiniteHorizon)
    (hw : w'.point S 0 = w.point S n) (hu : u'.point S 0 = u.point S n) :
    (Summable (fun i : ℕ => diff w u i) →
      forward w u 0 = u.elapsed n - w.elapsed n + forward w' u' 0) ∧
    (Summable (fun i : ℕ => diff w' u' (-(i:ℤ)-1)) →
      Section.backward w u 0 = u.elapsed n - w.elapsed n + Section.backward w' u' 0) := by
  have hd : ∀ i, diff w' u' i = diff w u ((n:ℤ)+i) := by
    intro i
    rw [diff,diff,length_return hT hu,length_return hT hw]
  have he : u.elapsed n - w.elapsed n = ∑ i ∈ Finset.range n, diff w u i := by
    rw [elapsed,elapsed,← Finset.sum_sub_distrib]; rfl
  rw [he]
  constructor
  · intro hs
    simp only [forward,Nat.cast_zero,zero_add,hd]
    simpa only [Nat.add_comm _ n,Nat.cast_add] using (hs.sum_add_tsum_nat_add n).symm
  intro hs
  have hf : (∑ i ∈ Finset.range n, diff w' u' (-(i:ℤ)-1)) =
      ∑ i ∈ Finset.range n, diff w u i := by
    rw [← Finset.sum_range_reflect (fun i : ℕ => diff w u i) n]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hd]
    have := Finset.mem_range.mp hi
    exact congrArg (diff w u) (by omega)
  have ht : (∑' i : ℕ, diff w' u' (-((↑(i+n)):ℤ)-1)) =
      ∑' i : ℕ, diff w u (-(i:ℤ)-1) := by
    refine tsum_congr fun i => ?_
    rw [hd]
    exact congrArg (diff w u) (by omega)
  have hh := hs.sum_add_tsum_nat_add n
  rw [hf,ht] at hh
  simp only [Section.backward,Nat.cast_zero,neg_zero,zero_sub]
  linarith only [hh]

end Flows.Billiards3D.Section.Orbit
