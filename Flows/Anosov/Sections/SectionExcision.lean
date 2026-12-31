module

public import Flows.Anosov.Sections.SectionNoReturn
public import Mathlib.Tactic.Linarith

/-! # Closed intervals after excision -/

@[expose] public section
open Set
noncomputable section
namespace Flows.Anosov.Flow

/-- A closed interval surviving the excisions in Lemma 16.1.
Each bad set has diameter at most b. Place one more closed trial
interval than there are bad sets, with gaps strictly larger than b. -/
theorem free_interval (n : ℕ) (bad : Fin n → Set ℝ) {a b L : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hl : (n:ℝ)*(2*a+b)+a ≤ L)
    (hd : ∀ j, ∀ x ∈ bad j, ∀ y ∈ bad j, y-x ≤ b) :
    ∃ z : ℝ, 0 ≤ z ∧ z+a ≤ L ∧ ∀ j, Disjoint (Icc z (z+a)) (bad j) := by
  classical
  let w := 2*a+b
  have hw : 0 ≤ w := by unfold w; linarith
  let z (k : Fin (n+1)) : ℝ := k.val * w
  have hz (k) : 0 ≤ z k := mul_nonneg (Nat.cast_nonneg _) hw
  have he (k) : z k + a ≤ L := by
    have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    exact (add_le_add_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hk) hw) a).trans hl
  by_contra hf
  have hit (k) : ∃ j, ∃ x ∈ Icc (z k) (z k+a), x ∈ bad j := by
    by_contra h
    exact hf ⟨z k,hz k,he k,fun j => Set.disjoint_left.mpr
      fun x hx hy => h ⟨j,x,hx,hy⟩⟩
  choose f x hx hm using hit
  have sep (i j) (h : i < j) : f i ≠ f j := by
    intro e
    have hij : i.val + 1 ≤ j.val := h
    have hs : z i + w ≤ z j := by
      have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hij) hw
      simpa [z,add_mul] using hh
    have hu := hd (f j) (x i) (e ▸ hm i) (x j) (hm j)
    change z i + (2*a+b) ≤ z j at hs
    linarith only [hs,ha,hu,(hx i).2,(hx j).1]
  have hi : Function.Injective f := by
    intro i j h
    exact le_antisymm (le_of_not_gt (fun e => sep j i e h.symm))
      (le_of_not_gt (fun e => sep i j e h))
  have := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin] at this
  omega

end Flows.Anosov.Flow
