module

public import Flows.Framework.Recovery.PlateauDerivative

/-! # Partition of unity in the height variable -/

@[expose] public section
open MeasureTheory Set Filter Real
namespace Flows.Framework.HeightPartition
noncomputable section
open scoped Topology ContDiff
variable {R s : ℝ}

/-- Height partition.
Keep the central cutoff at index zero. Each subsequent piece
is the increase in that cutoff when the radius grows by one. -/
def piece (R : ℝ) : ℕ → ℝ → ℝ
  | 0 => plateau R
  | i+1 => plateau (R+i+1) - plateau (R+i)

/-- Range of the pieces.
Monotonicity in the radius gives nonnegative differences. -/
theorem range_piece (hr : 0 ≤ R) (i : ℕ) (s : ℝ) : piece R i s ∈ Icc (0 : ℝ) 1 := by
  cases i with
  | zero => exact plateau_range hr s
  | succ i =>
    exact ⟨sub_nonneg.mpr (plateau_mono s (by linarith : R+i ≤ R+i+1)),
      (sub_le_self _ (plateau_range (by positivity : 0 ≤ R+i) s).1).trans
        (plateau_range (by positivity : 0 ≤ R+i+1) s).2⟩

/-- Outer support.
The last possible height increases by one per index. -/
theorem outer (hr : 0 ≤ R) (i : ℕ) (hs : R+i+1 ≤ |s|) : piece R i s = 0 := by
  cases i with
  | zero => exact plateau_zero hr (by simpa using hs)
  | succ i =>
    push_cast at hs
    simp only [piece,Pi.sub_apply]
    rw [plateau_zero (by positivity) (by linarith),plateau_zero (by positivity) (by linarith),
      sub_zero]

/-- Inner support of a positive piece.
Where the smaller cutoff is one, the difference vanishes. -/
theorem inner (i : ℕ) (hs : |s| ≤ R+i) : piece R (i+1) s = 0 := by
  simp only [piece,Pi.sub_apply]
  rw [plateau_one (by linarith),plateau_one hs,sub_self]

/-- Smooth pieces.
Both terms are smooth at every height. -/
theorem smooth (R : ℝ) (i : ℕ) : ContDiff ℝ ∞ (piece R i) := by
  cases i with
  | zero => exact plateau_smooth _
  | succ i => exact (plateau_smooth _).sub (plateau_smooth _)

/-- Uniform first derivative.
One constant works for all radii and indices. -/
theorem derivative_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ R i s, |deriv (piece R i) s| ≤ B := by
  obtain ⟨B,hB,hb⟩ := plateau_bound
  have hd (r : ℝ) := (plateau_smooth r).differentiable (by simp)
  refine ⟨B+B,by positivity,fun R i s => ?_⟩
  cases i with
  | zero => exact (hb R s).trans (by linarith)
  | succ i =>
    rw [piece,deriv_sub (hd _ s) (hd _ s)]
    exact (abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _))

/-- Partial sum.
Successive differences telescope to the enlarged cutoff. -/
theorem partial_sum (R : ℝ) (n : ℕ) (s : ℝ) :
    ∑ i ∈ Finset.range (n+1), piece R i s = plateau (R+n) s := by
  induction n with
  | zero => simp [piece]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,piece,Pi.sub_apply,Nat.cast_succ,← add_assoc]
    ring

/-- Partition identity.
At a fixed height the terms are eventually zero, and the
partial sum equals one once the central interval reaches it. -/
theorem sum_piece (R s : ℝ) : HasSum (fun i => piece R i s) 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|s|-R)
  have hs : Summable fun i => piece R i s := by
    apply summable_of_ne_finset_zero (s := Finset.range (n+1))
    intro i hi
    have he := le_of_not_gt (mt Finset.mem_range.mpr hi)
    cases i with
    | zero => omega
    | succ i =>
      have hl : (n : ℝ) ≤ i := by exact_mod_cast Nat.le_of_succ_le_succ he
      exact inner i (by linarith)
  have ht := hs.hasSum.tendsto_sum_nat
  have hu : Tendsto (fun k => ∑ i ∈ Finset.range k, piece R i s) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (n+1)] with k hk
    cases k with
    | zero => omega
    | succ k =>
      have hl : (n : ℝ) ≤ k := by exact_mod_cast Nat.le_of_succ_le_succ hk
      rw [partial_sum,plateau_one (by linarith)]
  exact tendsto_nhds_unique ht hu ▸ hs.hasSum

end
end Flows.Framework.HeightPartition
