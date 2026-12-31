import Flows.Billiards3D.Tangencies.ContactSheet

/-! # Synchronization up to the first grazing
No bound on the number of possible continuations is used.
-/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ}

variable {a' : ℕ → Orbit T} {y : Positions} {z' : Word T} {b : Label T}

theorem IncomingMark.transfer (h : IncomingMark T x i b)
    (he : state x i = state y i) (hl : length x i ≤ length y i) :
    IncomingMark T y i b := by
  obtain ⟨t,ht,hs,hp⟩ := h
  have hq : x i = y i := congrArg Prod.fst he
  have hv : velocity x i = velocity y i := congrArg Prod.snd he
  rw [hq,hv] at hs hp
  exact ⟨t,⟨ht.1,ht.2.trans hl⟩,hs,hp⟩

namespace Converges

theorem shorter_mark (hx : Converges a x z) (hy : Converges a' y z')
    (he : state x i = state y i) (hl : length x i < length y i) :
    IncomingMark T x i (z (i+1)) := by
  have hs := hx.sphere (i+1)
  rw [flight (hx.positive i)] at hs
  refine ⟨length x i,⟨hx.positive _,le_rfl⟩,hs,?_⟩
  have hq : x i = y i := congrArg Prod.fst he
  have hv : velocity x i = velocity y i := congrArg Prod.snd he
  rw [hq,hv] at hs ⊢
  exact hy.interior_tangent ⟨hx.positive i,hl⟩ _ hs

theorem sync_step (hx : Converges a x z) (hy : Converges a' y z')
    (he : state x i = state y i) (hn : ∀ c : Label T, ¬ IncomingMark T x i c) :
    length x i = length y i ∧ state x (i+1) = state y (i+1) ∧
      ∀ c : Label T, ¬ IncomingMark T y i c := by
  have hl : length x i = length y i := by
    rcases lt_trichotomy (length x i) (length y i) with h|h|h
    · exact (hn _ (hx.shorter_mark hy he h)).elim
    · exact h
    · exact (hn _ ((hy.shorter_mark hx he.symm h).transfer he.symm h.le)).elim
  have hq : x i = y i := congrArg Prod.fst he
  have hv : velocity x i = velocity y i := congrArg Prod.snd he
  have hq' : x (i+1) = y (i+1) := by
    rw [flight (hx.positive i),flight (hy.positive i),hq,hv,hl]
  refine ⟨hl,?_,fun c h => hn c (h.transfer he.symm hl.symm.le)⟩
  rw [state,state,hx.reflection,hy.reflection,hq',hv]

theorem sync_clear (hx : Converges a x z) (hy : Converges a' y z')
    (h0 : state x 0 = state y 0) {j : ℕ}
    (hn : ∀ l : ℕ, l < j → ∀ c : Label T, ¬ IncomingMark T x l c) :
    (∀ l : ℕ, l < j → ∀ c : Label T, ¬ IncomingMark T y l c) ∧
    ∀ l : ℕ, l ≤ j → state x l = state y l := by
  have hs (l : ℕ) (hl : l ≤ j) : state x l = state y l := by
    induction l with
    | zero => simpa using h0
    | succ l ih =>
      rw [Nat.cast_succ]
      exact (hx.sync_step hy (ih (by omega)) (hn l hl)).2.1
  exact ⟨fun l hl => (hx.sync_step hy (hs l hl.le) (hn l hl)).2.2,hs⟩

theorem sync (hx : Converges a x z) (hy : Converges a' y z')
    (h0 : state x 0 = state y 0) {j : ℕ}
    (hm : IncomingMark T x j b)
    (hn : ∀ l : ℕ, l < j → ∀ c : Label T, ¬ IncomingMark T x l c)
    (hone : ∀ c : Label T, IncomingMark T x j c → c = b) :
    IncomingMark T y j b ∧
    (∀ l : ℕ, l < j → ∀ c : Label T, ¬ IncomingMark T y l c) ∧
    ∀ l : ℕ, l ≤ j → state x l = state y l := by
  obtain ⟨hc,hs⟩ := hx.sync_clear hy h0 hn
  refine ⟨?_,hc,hs⟩
  have he := hs j le_rfl
  rcases le_or_gt (length x j) (length y j) with hl|hl
  · exact hm.transfer he hl
  have h := hy.shorter_mark hx he.symm hl
  exact (hone _ (h.transfer he.symm hl.le)) ▸ h

end Converges

end Flows.Billiards3D.Section.Polygon
end
