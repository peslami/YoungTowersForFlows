module

public import Flows.Framework.Towers.BlockBranches

/-! # Stable and unstable returns along finite words

The two flow identities are proved separately. The identity between
the clocks uses telescoping, so it remains an equality of real times
even on periodic orbits.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
variable {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}

/-- Last summand. The last time is evaluated at
the future reached after the previous returns. -/
theorem elapsed_last (F : X → X) (r : X → ℝ) (n : ℕ) (x : X) :
    elapsed F r (n+1) x = elapsed F r n x + r (F^[n] x) := by
  rw [elapsed_eq,elapsed_eq,Finset.sum_range_succ]

/-- Word clock identity. The intermediate shifts
cancel without any sign condition on the times. -/
theorem word_clock (hc : ∀ i x, x ∈ A i → ∀ y,
    B.timeS x = B.timeU i y + B.shift (F x) (B.stable i y) - B.shift x y)
    (w : List ι) (x : X) (hx : x ∈ wordStrip F A w) (y : Y) :
    elapsed F B.timeS w.length x =
      B.wordTime w y + B.shift (F^[w.length] x) (B.prefix w y) - B.shift x y := by
  induction w with
  | nil => simp [elapsed,BranchData.wordTime,BranchData.prefix]
  | cons i w ih =>
    rw [List.length_cons,elapsed_last,ih hx.2,hc i _ hx.1 (B.prefix w y),
      iterate_succ_apply',BranchData.wordTime]
    simp only [BranchData.prefix,List.foldr_cons]
    ring

/-- Lower bound for unstable times. Each letter
contributes at least the same lower bound. -/
theorem word_lowerU {c : ℝ} (h : ∀ i y, c ≤ B.timeU i y) (w : List ι) (y : Y) :
    w.length * c ≤ B.wordTime w y := by
  induction w with
  | nil => simp [BranchData.wordTime]
  | cons i w ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,BranchData.wordTime]
    exact add_le_add ih (h _ _)

variable {M : Type*} [MeasurableSpace M] {ψ : BorelFlow M} {b : X × Y → M}

/-- Stable word return. Compose the orbit segments
from the stable origins in the order of departure. -/
theorem word_returnS (hs : ∀ i x, x ∈ A i → ∀ y,
    ψ.act (B.timeS x) (b (x,y)) = b (F x,B.stable i y))
    (w : List ι) (x : X) (hx : x ∈ wordStrip F A w) (y : Y) :
    ψ.act (elapsed F B.timeS w.length x) (b (x,y)) =
      b (F^[w.length] x,B.prefix w y) := by
  induction w with
  | nil => exact ψ.zero _
  | cons i w ih =>
    rw [List.length_cons,elapsed_last,add_comm,ψ.add,ih hx.2,iterate_succ_apply']
    exact hs i _ hx.1 _

/-- Unstable word return. The last segment begins
at the past coordinate supplied by the shorter word. -/
theorem word_returnU (hu : ∀ i x, x ∈ A i → ∀ y,
    ψ.act (B.timeU i y) (b (x,y)) = b (F x,B.stable i y))
    (w : List ι) (x : X) (hx : x ∈ wordStrip F A w) (y : Y) :
    ψ.act (B.wordTime w y) (b (x,y)) = b (F^[w.length] x,B.prefix w y) := by
  induction w with
  | nil => exact ψ.zero _
  | cons i w ih =>
    rw [List.length_cons,BranchData.wordTime,add_comm,ψ.add,ih hx.2,iterate_succ_apply']
    exact hu i _ hx.1 _

end Flows.Framework
