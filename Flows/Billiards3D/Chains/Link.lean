import Flows.Billiards3D.BilateralExchange.BilateralExchange
import Flows.Billiards3D.FluxCharts.Rejections

/-! # Synchronized links on the shifted collision section

Each edge retains its source lifts and one common change of origin. The
change of origin is simultaneous, so the index difference is exactly zero.
-/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u v : Orbit T} {e t α k b B r C : ℝ}
local notation "X" => E3 × E3
variable {x y z : X} {Y Z Q : Set (X)}

def HalfLink (w u : Orbit T) (back : Bool) : Prop :=
  ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ ∀ i : ℤ, (if back then i ≤ 0 else 0 ≤ i) →
    w.ball i = u.ball i ∧ ‖w.q i-u.q i‖ ≤ B * scale r i ∧ ‖w.v i-u.v i‖ ≤ B * scale r i

def Edge (T : Table) (x y : X) : Prop :=
  ∃ (w u : Orbit T) (back : Bool) (j : ℤ) (a d : Fin 3 → ℤ), HalfLink w u back ∧
    x = tshift a (w.atSection j) ∧ y = tshift d (u.atSection j)

/-- Closure on permitted regular vertices. -/
inductive Chain (T : Table) (Y : Set (X)) : X → X → Prop where
  | single {x y : X} : x ∈ Y → y ∈ Y → Edge T x y → Chain T Y x y
  | trans {x y z : X} : Chain T Y x y → Chain T Y y z → Chain T Y x z

theorem HalfLink.symm {back : Bool} (h : HalfLink w u back) : HalfLink u w back := by
  obtain ⟨B,r,hB,hr,h⟩ := h
  refine ⟨B,r,hB,hr,?_⟩
  intro i hi
  rw [norm_sub_rev (u.q i),norm_sub_rev (u.v i)]
  exact ⟨(h i hi).1.symm,(h i hi).2⟩

theorem Edge.symm (h : Edge T x y) : Edge T y x := by
  obtain ⟨w,u,back,j,a,d,h,e,f⟩ := h
  exact ⟨u,w,back,j,d,a,h.symm,f,e⟩

theorem Chain.symm (h : Chain T Y x y) : Chain T Y y x := by
  induction h with
  | single a b h => exact .single b a h.symm
  | trans _ _ h g => exact g.trans h

theorem Chain.ends (h : Chain T Y x y) : x ∈ Y ∧ y ∈ Y := by
  induction h with
  | single a b _ => exact ⟨a,b⟩
  | trans _ _ h g => exact ⟨h.1,g.2⟩

theorem Chain.mono (h : Chain T Y x y) (hs : Y ⊆ Z) : Chain T Z x y := by
  induction h with
  | single a b h => exact .single (hs a) (hs b) h
  | trans _ _ f g => exact f.trans g

theorem Chain.constant {A : Type*} {f : (X) → A} (h : Chain T Y x y)
    (hf : ∀ x ∈ Y, ∀ y ∈ Y, Edge T x y → f x = f y) : f x = f y := by
  induction h with
  | single a b h => exact hf _ a _ b h
  | trans _ _ g k => exact g.trans k

theorem Chain.refl (w : Orbit T) (hx : w.atSection 0 ∈ Y) :
    Chain T Y (w.atSection 0) (w.atSection 0) := by
  refine .single hx hx ⟨w,w,false,0,0,0,⟨1,1,one_pos,one_pos,?_⟩,?_,?_⟩
  · intro i _
    simpa using (scale_pos 1 i).le
  all_goals simp [tshift,lattice_zero]

theorem Junction.edges (h : Junction w u v b B r) (he : w.ball 0 = u.ball 0)
    (hB : 0 < B) (hr : 0 < r) :
    Edge T (w.atSection 0) (v.atSection 0) ∧ Edge T (v.atSection 0) (u.atSection 0) := by
  constructor
  · apply Edge.symm
    refine ⟨v,w,true,0,0,0,⟨B,r,hB,hr,?_⟩,?_,?_⟩
    · intro i hi
      change i ≤ 0 at hi
      exact ⟨by simp [h.word,splice,hi], h.links.1 i hi⟩
    all_goals simp [tshift,lattice_zero]
  refine ⟨v,u,false,0,0,0,⟨B,r,hB,hr,?_⟩,?_,?_⟩
  · intro i hi
    change 0 ≤ i at hi
    refine ⟨?_, h.links.2 i hi⟩
    rw [h.word,splice]
    split_ifs with h'
    · rwa [le_antisymm h' hi]
    rfl
  all_goals simp [tshift,lattice_zero]

end Flows.Billiards3D.Section.Polygon
end
