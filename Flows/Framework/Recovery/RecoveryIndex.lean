module

public import Flows.Framework.Recovery.PartitionIntegral

/-! # Grouping the initial mean and successive differences by depth -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.Recovery
noncomputable section
variable {N k e : ℕ} {p : ℕ × ℕ} {A B C c q : ℝ}

/-- Depth and label.
The first coordinate of the input counts returns beyond the
initial return number `N`. The second is the shell index.
Reserve depth zero for the central piece of the initial mean. -/
def place (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (if p = (0,0) then 0 else N+p.1+p.2,p.1)

/-- Distinct labels.
The label recovers the additional return count. Except at the
reserved depth, subtraction then recovers the shell index. -/
theorem place_injective (N : ℕ) : Injective (place N) := by
  rintro ⟨j,i⟩ ⟨l,m⟩
  simp only [place,Prod.mk.injEq]
  split_ifs <;> omega

/-- Range of labels.
At depth `k` there are at most `k+1` available labels. -/
theorem place_le (N : ℕ) (p : ℕ × ℕ) : (place N p).2 ≤ (place N p).1 := by
  unfold place
  split
  · subst p; exact le_rfl
  omega

/-- Grouped data.
Use a specified default value for unused labels. -/
def grouped {Z : Type*} (N : ℕ) (z : Z) (F : ℕ × ℕ → Z) (k e : ℕ) :=
  extend (place N) F (fun _ => z) (k,e)

/-- Assigned piece.
Grouping retains the data at the assigned label. -/
theorem assigned {Z : Type*} (N : ℕ) (z : Z) (F : ℕ × ℕ → Z) (p : ℕ × ℕ) :
    grouped N z F (place N p).1 (place N p).2 = F p :=
  (place_injective N).extend_apply F _ p

/-- Unused label.
The default value is used exactly as prescribed off the image. -/
theorem unused {Z : Type*} (z : Z) (F : ℕ × ℕ → Z) (h : (k,e) ∉ range (place N)) :
    grouped N z F k e = z :=
  extend_apply' _ _ _ h

/-- Regrouping a summable family.
Sum first over the finite label range at each depth. Empty
labels contribute zero and the total is unchanged. -/
theorem grouped_sum {F : ℕ × ℕ → ℝ} {x : ℝ} (N : ℕ) (h : HasSum F x) :
    HasSum (fun k => ∑ e ∈ Finset.range (k+1), grouped N 0 F k e) x := by
  have he : HasSum (extend (place N) F 0) x := (hasSum_extend_zero (place_injective N)).mpr h
  refine he.prod_fiberwise fun k => hasSum_sum_of_ne_finset_zero ?_
  intro e he
  change grouped N 0 F k e = 0
  apply unused
  rintro ⟨p,hp⟩
  have ht := place_le N p
  rw [hp] at ht
  exact he (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))

end
end Flows.Framework.Recovery
