module

public import Flows.Framework.Suspension.RectangleBounds

/-! # Lower bounds on signed times between complete blocks -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.BlockData
open Tower Past
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} {D : BlockData ψ X Y ι} {k : ℕ} {K : ℝ}

/-- Domain of consecutive departures. A unit
clock records which departures are defined. No positivity of either
original clock is imposed. -/
def departures (D : BlockData ψ X Y ι) : PartialReturn X :=
  ⟨D.F,fun _ => 1,⋃ i, D.A i,1,one_pos,fun _ _ => le_rfl⟩

/-- Stable return after grouping.
The lower bound is used only on the domain of complete blocks. -/
def groupedReturn (D : BlockData ψ X Y ι) (n : ℕ) (c : ℝ) (hc : 0 < c)
    (hl : ∀ x ∈ ⋃ w, blockStrip D.F D.A n w, c ≤ elapsed D.F D.B.timeS n x) :
    PartialReturn X :=
  ⟨D.F^[n],elapsed D.F D.B.timeS n,⋃ w, blockStrip D.F D.A n w,c,hc,hl⟩

/-- Validity of a grouped orbit.
The arrival itself need not belong to the departure domain. -/
theorem grouped_valid {n : ℕ} {c : ℝ} {hc : 0 < c}
    {hl : ∀ x ∈ ⋃ w, blockStrip D.F D.A n w, c ≤ elapsed D.F D.B.timeS n x}
    (x : X) (j : ℕ) :
    (D.groupedReturn n c hc hl).valid x j ↔ D.departures.valid x (n*j) := by
  rw [← D.departures.valid_blocks]
  exact forall_congr' fun _ => forall_congr' fun _ => block_domain _ _ _ _

namespace Bounds
variable (L : D.Bounds k)
include L

/-- Positive length. The contraction bound rules
out a block of length zero. -/
theorem length_pos : 0 < k := by
  by_contra! hn
  have hh := L.dominates.trans_lt L.strict
  rw [Nat.eq_zero_of_le_zero hn,pow_zero] at hh
  exact lt_irrefl _ hh

/-- One-step lower bound. If the stable clock were
less than minus twice the shift bound at a departure, every unstable
time on that strip would be negative. Repeating the symbol contradicts
the positive lower bound on complete unstable words. -/
theorem one_step (hb : ∀ x y, |D.B.shift x y| ≤ K)
    (x : X) (hx : x ∈ ⋃ i, D.A i) : -(2*K) ≤ D.B.timeS x := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  by_contra! ht
  have hu (y : Y) : D.B.timeU i y ≤ 0 := by
    linarith only [ht,D.clock i x hi y,(abs_le.mp (hb x y)).2,
      (abs_le.mp (hb (D.F x) (D.B.stable i y))).1]
  have h (n : ℕ) : D.B.wordTime (List.ofFn (fun _ : Fin n => i)) D.start ≤ 0 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [List.ofFn_succ,BranchData.wordTime]
      exact add_nonpos ih (hu _)
  exact L.positive.not_ge ((L.lowerU _ _).trans (h k))

/-- Remainder of a stable sum.
Each complete block supplies its lower bound. At most k original
departures remain, each with a uniform lower bound. -/
theorem elapsed_bound (hK : 0 ≤ K) (hb : ∀ x y, |D.B.shift x y| ≤ K)
    (n : ℕ) (x : X) (hx : D.departures.valid x n) :
    (n/k : ℕ) * L.c - k*(2*K) ≤ elapsed D.F D.B.timeS n x := by
  have hq := Nat.mul_div_le n k
  have hm : D.departures.valid x (k*(n/k)) := fun j hj => hx j (hj.trans_le hq)
  let R := D.groupedReturn k L.c L.positive L.lower
  have hs : (n/k : ℕ) * L.c ≤ elapsed D.F D.B.timeS (k*(n/k)) x := by
    rw [← elapsed_blocks]
    exact R.elapsed_lower ((grouped_valid _ _).mpr hm)
  let m := n - k*(n/k)
  have hn : k*(n/k)+m = n := Nat.add_sub_of_le hq
  have hmk : m ≤ k := by
    rw [show m = n % k from Nat.mod_eq_sub_mul_div.symm]
    exact (Nat.mod_lt n L.length_pos).le
  have hr : m * (-(2*K)) ≤ elapsed D.F D.B.timeS m (D.F^[k*(n/k)] x) := by
    rw [elapsed_eq]
    simpa using Finset.sum_le_sum (s := Finset.range m)
      (f := fun _ => -(2*K)) (g := fun j => D.B.timeS (D.F^[j] (D.F^[k*(n/k)] x)))
      (fun j hj => L.one_step hb _ (by
        rw [← iterate_add_apply]
        exact hx _ (show j+k*(n/k) < n by have := Finset.mem_range.mp hj; omega)))
  rw [show elapsed D.F D.B.timeS n x = _ from
    (congrArg (fun j => elapsed D.F D.B.timeS j x) hn.symm).trans (elapsed_split _ _ _ _ _)]
  linarith only [hs,hr,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk : (m:ℝ) ≤ k)
    (show 0 ≤ 2*K by positivity)]

end Bounds
end Flows.Framework.BlockData
