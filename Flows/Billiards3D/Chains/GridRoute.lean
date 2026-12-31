import Flows.Billiards3D.ExceptionalVolume.Shape

/-! # Paths on the four-dimensional grid avoiding prescribed vertices -/

open Finset Relation
namespace Flows.Billiards3D.Section.Polygon.Grid
variable {k : ℕ}

abbrev Vertex (k : ℕ) := Fin 4 → Fin k

def adj (x y : Vertex k) : Prop :=
  ∀ i, (x i).val ≤ (y i).val + 1 ∧ (y i).val ≤ (x i).val + 1

def step (B : Finset (Vertex k)) (x y : Vertex k) : Prop :=
  x ∉ B ∧ y ∉ B ∧ adj x y

variable {B : Finset (Vertex k)} {x y : Vertex k}

theorem reverse_path (h : ReflTransGen (step B) x y) : ReflTransGen (step B) y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head ⟨e.2.1,e.1,fun i => (e.2.2 i).symm⟩ ih

/-- Change coordinates in order. Permit the whole line as an overestimate of a segment. -/
def line (x y : Vertex k) (i : Fin 4) (n : Fin k) : Vertex k :=
  fun j => if j < i then y j else if j = i then n else x j

theorem traverse (i : Fin 4) (hc : ∀ n, line x y i n ∉ B) (m n : Fin k) :
    ReflTransGen (step B) (line x y i m) (line x y i n) := by
  have from_zero (r : ℕ) (hr : r < k) :
      ReflTransGen (step B) (line x y i ⟨0,by omega⟩) (line x y i ⟨r,hr⟩) := by
    induction r with
    | zero => exact .refl
    | succ r ih =>
      refine .tail (ih (by omega)) ⟨hc _,hc _,?_⟩
      intro j
      unfold line
      split
      · omega
      split <;> simp
      omega
  exact (reverse_path (from_zero _ m.isLt)).trans (from_zero _ n.isLt)

def corner (x y : Vertex k) (r : ℕ) : Vertex k :=
  fun j => if j.val < r then y j else x j

theorem route (hc : ∀ i n, line x y i n ∉ B) : y ∉ B ∧ ReflTransGen (step B) x y := by
  have travel (r : ℕ) (hr : r ≤ 4) : ReflTransGen (step B) x (corner x y r) := by
    induction r with
    | zero => rw [show corner x y 0 = x by funext j; simp [corner]]
    | succ r ih =>
      let i : Fin 4 := ⟨r,hr⟩
      have h₁ : line x y i (x i) = corner x y r := by
        funext j
        by_cases h : j = i
        · subst j; simp [line,corner,i]
        simp only [line,corner,Fin.lt_def,show i.val = r from rfl,h,↓reduceIte]
      have h₂ : line x y i (y i) = corner x y (r+1) := by
        funext j
        have : i.val = r := rfl
        unfold line corner
        split_ifs with h h' h''
        all_goals first | rfl | exact congrArg y (by omega) | omega
      apply (ih (by omega)).trans
      rw [← h₁,← h₂]
      exact traverse i (hc i) _ _
  have hy : line x y 3 (y 3) = y := by
    funext j
    by_cases hj : j = 3
    · subst j; simp [line]
    simp [line,show j < 3 by omega]
  have h₄ : corner x y 4 = y := funext fun j => by simp [corner,j.isLt]
  exact ⟨hy ▸ hc 3 (y 3),h₄ ▸ travel 4 le_rfl⟩
end Flows.Billiards3D.Section.Polygon.Grid
