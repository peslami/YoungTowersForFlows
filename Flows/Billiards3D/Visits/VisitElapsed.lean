import Flows.Billiards3D.Visits.VisitFour
import Flows.Billiards3D.Geometry.Transverse

/-! # VisitElapsed -/

open Billiard3D Set Real
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
variable {T : Table} {w u : Orbit T} {C lam : ℝ}

/-- Elapsed time from the initial contact to collision n,
before the common section offset is subtracted. -/
def elapsed (w : Orbit T) (n : ℕ) := ∑ j ∈ Finset.range n, w.length j

/-- Elapsed succ. -/
theorem elapsed_succ (w : Orbit T) (n : ℕ) :
    w.elapsed (n+1) = w.elapsed n + w.length n := Finset.sum_range_succ _ _

/-- Elapsed nonneg. -/
theorem elapsed_nonneg (w : Orbit T) (n : ℕ) : 0 ≤ w.elapsed n :=
  Finset.sum_nonneg fun _ _ => (w.length_pos _).le

/-- Elapsed bounds. -/
theorem elapsed_bounds (w : Orbit T) (d : Control T) (n : ℕ) :
    n*d.δ ≤ w.elapsed n ∧ w.elapsed n ≤ n*d.L := by
  constructor
  · simpa [elapsed] using (Finset.sum_le_sum (s := Finset.range n)
      (fun j _ => d.lower w j))
  · simpa [elapsed] using (Finset.sum_le_sum (s := Finset.range n)
      (fun j _ => d.upper w j))

/-- At index n the difference of the two arrival times
after the initial shift is precisely the remaining alignment. -/
theorem residual (h : PairRates T C lam) (hu : Agree w u (Ici 0)) (n : ℕ) :
    forward w u 0 = u.elapsed n - w.elapsed n + forward w u n := by
  have hs := (h.future_sum hu).sum_add_tsum_nat_add n
  simp only [forward,Nat.cast_zero,zero_add]
  simp only [Nat.add_comm _ n,diff,Nat.cast_add,Finset.sum_sub_distrib] at hs
  simpa only [diff,Nat.cast_add,elapsed,Finset.sum_sub_distrib] using hs.symm

/-- The half-open flight intervals cover all nonnegative
times. A contact belongs to the outgoing flight. -/
theorem flight_index (w : Orbit T) (d : Control T) {t : ℝ} (ht : 0 ≤ t) :
    ∃ i : ℕ, t ∈ Ico (w.elapsed i) (w.elapsed (i+1)) := by
  have hd := d.gap.1
  obtain ⟨n,hn⟩ := exists_nat_gt (t/d.δ)
  have hx : ∃ i : ℕ, t < w.elapsed i :=
    ⟨n,((div_lt_iff₀ hd).mp hn).trans_le (w.elapsed_bounds d n).1⟩
  have hj := Nat.find_spec hx
  generalize he : Nat.find hx = k at hj
  cases k with
  | zero => simp [elapsed] at hj; exact (ht.not_gt hj).elim
  | succ i =>
    exact ⟨i,le_of_not_gt (Nat.find_min hx (by omega)),hj⟩

end Flows.Billiards3D.Section.Orbit
