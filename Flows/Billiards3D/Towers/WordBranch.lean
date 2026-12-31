import Flows.Billiards3D.Towers.WordCode

/-! # All-point bijections for a finite return word -/

open Set Billiard3D Real MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam γ K : ℝ} {n₀ N k n : ℕ}
    (d : Coded S z β n₀ N C lam) (R : Steps S)

/-- Returned future. -/
def nextFuture (v : d.block.J) (x : d.block.I) :=
  (d.block.revisit R.next (x,v)).1

/-- Returned past for the word of a reference future. -/
def nextPast (x : d.block.I) (y : d.block.J) :=
  (d.block.revisit R.next (x,y)).2

/-- Inverse branch at a representative of a strip. -/
def inverseFuture (v : d.block.J) (x : d.block.I) (u : d.block.I) :=
  (d.block.revisit R.prev (u,d.nextPast R x v)).1

variable {v : d.block.J} {x t : d.block.I} {w : ReturnWord T}

set_option maxHeartbeats 600000 in
/-- Product form of the first return. -/
theorem product_return (h₃ : d.block.Spaced k) (hx : x ∈ d.strip R v w)
    (ht : t ∈ d.strip R v w) (y : d.block.J) :
    d.block.revisit R.next (t,y) = (d.nextFuture R v t,d.nextPast R x y) := by
  apply Prod.ext
  · exact (d.block.common_future R h₃ t y v).2
  change (d.block.revisit R.next (t,y)).2 = (d.block.revisit R.next (x,y)).2
  exact d.returned_past R (x := t) (x' := x) (n := w.1) (y := y) (d.strip_hit R h₃ ht y) (d.strip_hit R h₃ hx y)
    (d.strip_prefix R (w := w) (x := t) (x' := x) (v := v) ht hx)

/-- Left inverse at every point of the strip. -/
theorem inverse_after (h₃ : d.block.Spaced k) (hx : x ∈ d.strip R v w)
    (hw : 1 ≤ w.1) (ht : t ∈ d.strip R v w) :
    d.inverseFuture R v x (d.nextFuture R v t) = t := by
  have h := (d.block.revisit_inv R.next_maps R.prev_next
    (hw.trans_eq (d.strip_hit R h₃ ht v).symm)).2
  rw [d.product_return R h₃ hx ht] at h
  exact congrArg Prod.fst h

/-- Inverse branches with an arbitrary prescribed future.
All pasts paired with the same returned past go back the same number of steps. -/
theorem inverse_point (h₃ : d.block.Spaced k) (hx : x ∈ d.strip R v w)
    (hw : 1 ≤ w.1) (u : d.block.I) :
    d.block.hit R.prev (u,d.nextPast R x v) = w.1 ∧
      d.block.revisit R.prev (u,d.nextPast R x v) = (d.inverseFuture R v x u,v) := by
  have hn := d.strip_hit R h₃ hx v
  obtain ⟨h,h'⟩ := d.block.revisit_inv R.next_maps R.prev_next (hw.trans_eq hn.symm)
  obtain ⟨ht,hv⟩ := d.block.common_past R h₃ (d.nextPast R x v) u (d.nextFuture R v x)
  refine ⟨ht.trans (h.trans hn),Prod.ext rfl ?_⟩
  have he := congrArg Prod.snd h'
  exact hv.trans he

/-- The whole inverse image retains the prescribed word.
Agreement on the entire negative half at the return gives agreement on
the whole prefix before that return. -/
theorem inverse_strip (h₃ : d.block.Spaced k) (hx : x ∈ d.strip R v w)
    (hw : 1 ≤ w.1) (u : d.block.I) :
    d.inverseFuture R v x u ∈ d.strip R v w ∧
    d.nextFuture R v (d.inverseFuture R v x u) = u := by
  obtain ⟨hn,hp⟩ := d.inverse_point R h₃ hx hw u
  obtain ⟨he,hf⟩ := d.block.revisit_inv R.prev_maps R.next_prev (hw.trans_eq hn.symm)
  rw [hp,hn] at he
  rw [hp] at hf
  refine ⟨(d.code_iff R v _ w).mpr ⟨he,?_⟩,congrArg Prod.fst hf⟩
  have hu := d.prev_hit R hn
  rw [hp] at hu
  obtain ⟨hm,hq⟩ := d.block.revisit_inv R.next_maps R.prev_next
    (hw.trans_eq (d.strip_hit R h₃ hx v).symm)
  have hz := d.prev_hit R (hm.trans (d.strip_hit R h₃ hx v))
  rw [hq] at hz
  have ha : Agree (d.block.orbitAt (d.inverseFuture R v x u,v))
      (d.block.orbitAt (x,v)) (Icc 0 w.1) := by
    refine d.move_agreement hu hz ((d.same_second _ _).mp rfl) ?_
    intro i hi
    rw [mem_Icc] at hi
    rw [mem_Iic]
    omega
  intro i
  have ht := (d.forwardPairs_iff w.1 (d.inverseFuture R v x u,v) (x,v)).mp ha
  exact (ht i.val (Nat.le_of_lt_succ i.isLt)).trans (((d.code_iff R v x w).mp hx).2 i)

end Flows.Billiards3D.Section.Coded
