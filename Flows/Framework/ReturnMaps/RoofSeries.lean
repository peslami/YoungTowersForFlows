module

public import Flows.Framework.Sections.SectionReturn

/-! # Roof differences along a section orbit

Summation always starts at index zero. For the unstable alignment
we exchange the points and start one step in the past, incorporating
both the sign and the initial index.
-/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
open Tower
variable {S X ι M : Type*}

/-- Roof difference. The second point supplies
the positive term. -/
def roofDiff (f : S → S) (τ : S → ℝ) (p q : S) (j : ℕ) : ℝ :=
  τ (f^[j] q) - τ (f^[j] p)

/-- Alignment series. Use this sum on pairs
for which the roof differences are summable. -/
noncomputable def roofSum (f : S → S) (τ : S → ℝ) (p q : S) : ℝ :=
  ∑' j, roofDiff f τ p q j

variable {f g : S → S} {τ : S → ℝ} {p q z : S}

/-- Measurable series. Each summand uses a finite
iterate of a measurable map. -/
theorem measurable_roofSum [MeasurableSpace S] (hf : Measurable f) (ht : Measurable τ) :
    Measurable (uncurry (roofSum f τ)) := by
  exact Measurable.tsum (fun j =>
    (ht.comp ((hf.iterate j).comp measurable_snd)).sub
      (ht.comp ((hf.iterate j).comp measurable_fst)))

/-- Additivity. The intermediate terms cancel
before summation. -/
theorem roofSum_add (h : Summable (roofDiff f τ p q)) (k : Summable (roofDiff f τ q z)) :
    roofSum f τ p z = roofSum f τ p q + roofSum f τ q z := by
  rw [roofSum,roofSum,roofSum,← h.tsum_add k]
  exact tsum_congr fun j => by simp only [roofDiff]; ring

/-- Forward shift. The discarded initial terms
sum to the difference of the two elapsed times. -/
theorem roofSum_forward (h : Summable (roofDiff f τ p q)) (n : ℕ) :
    roofSum f τ (f^[n] p) (f^[n] q) =
      roofSum f τ p q + elapsed f τ n p - elapsed f τ n q := by
  rw [roofSum,roofSum,← h.sum_add_tsum_nat_add n,elapsed_eq,elapsed_eq]
  simp only [roofDiff,iterate_add_apply,Finset.sum_sub_distrib]
  ring

/-- Backward shift. For the backward sum a forward
step adds one new term. Induction gives the same correction as for
the forward sum. -/
theorem roofSum_backward (hi : LeftInverse g f)
    (h : Summable (roofDiff g τ (g q) (g p))) (n : ℕ) :
    roofSum g τ (g (f^[n] q)) (g (f^[n] p)) =
      roofSum g τ (g q) (g p) + elapsed f τ n p - elapsed f τ n q := by
  induction n generalizing p q with
  | zero => simp [elapsed]
  | succ n ih =>
    have hs : Summable (roofDiff g τ q p) := (summable_nat_add_iff 1).mp h
    have he := hs.tsum_eq_zero_add
    change roofSum g τ q p = τ p - τ q + roofSum g τ (g q) (g p) at he
    have hw : Summable (roofDiff g τ (g (f q)) (g (f p))) := by rwa [hi q,hi p]
    rw [iterate_succ_apply,iterate_succ_apply,ih hw,hi q,hi p,he,elapsed,elapsed]
    ring

end Flows.Framework
