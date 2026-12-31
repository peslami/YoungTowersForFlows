module

public import Flows.Framework.Sections.SectionClocks

/-! # The two saturated return conditions and the first-return words -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]

namespace SectionAgreement
variable {A : SectionAgreement S}

namespace Product
variable {D : A.Product X Y} {f : S → S} {n : ℕ}
    {x z u w : X} {y v y' v' : Y}

/-- Saturation of section hits. These are the two
clauses of (Q3), written with the forward iterate on both sides of the
return. -/
structure Saturated (D : A.Product X Y) (f : S → S) : Prop where
  forward : ∀ {n : ℕ}, 0 < n → ∀ {x y u v}, f^[n] (D.point (x,y)) = D.point (u,v) →
    ∀ y', ∃ v', f^[n] (D.point (x,y')) = D.point (u,v')
  backward : ∀ {n : ℕ}, 0 < n → ∀ {x y u v}, f^[n] (D.point (x,y)) = D.point (u,v) →
    ∀ u', ∃ x', f^[n] (D.point (x',y)) = D.point (u',v)

/-- First hit. Keep the first hit as a relation,
including on futures where no hit exists. -/
def First (D : A.Product X Y) (f : S → S) (x : X) (y : Y) (n : ℕ) : Prop :=
  IsLeast {j : ℕ | 0 < j ∧ f^[j] (D.point (x,y)) ∈ range D.point} n

/-- Independence of the first hit from the past.
An earlier return from the second point would give one from the first. -/
theorem Saturated.first (h : D.Saturated f) (hh : D.First f x y n) (v : Y) :
    D.First f x v n := by
  obtain ⟨⟨u,z⟩,he⟩ := hh.1.2
  obtain ⟨w,hw⟩ := h.forward hh.1.1 he.symm v
  refine ⟨⟨hh.1.1,(u,w),hw.symm⟩,?_⟩
  rintro j ⟨hj,⟨a,b⟩,hab⟩
  obtain ⟨c,hc⟩ := h.forward hj hab.symm y
  exact hh.2 ⟨hj,(a,c),hc.symm⟩

/-- Pullback of another terminal future. The entire
return word survives the pullback, as does the first-hit condition. -/
theorem Saturated.pullback (h : D.Saturated f) (hf : Injective f) (hr : A.Reindexes f)
    (hh : D.First f x y n) (hp : f^[n] (D.point (x,y)) = D.point (u,v)) (w : X) :
    ∃ z, f^[n] (D.point (z,y)) = D.point (w,v) ∧ D.First f z y n ∧
      A.agree 0 n (D.point (x,y)) (D.point (z,y)) := by
  obtain ⟨z,hz⟩ := h.backward hh.1.1 hp w
  refine ⟨z,hz,⟨⟨hh.1.1,(w,v),hz.symm⟩,?_⟩,?_⟩
  · rintro j ⟨hj,⟨a,b⟩,hab⟩
    by_contra! hj'
    have he : f^[n-j] (D.point (a,b)) = D.point (w,v) := by
      rw [hab,← iterate_add_apply,Nat.sub_add_cancel hj'.le,hz]
    obtain ⟨l,hl⟩ := h.backward (Nat.sub_pos_of_lt hj') he u
    have hh' : D.point (l,b) = f^[j] (D.point (x,y)) := by
      apply hf.iterate (n-j)
      rw [hl,← iterate_add_apply,Nat.sub_add_cancel hj'.le,hp]
    exact hj'.not_ge (hh.2 ⟨hj,(l,b),hh'⟩)
  · have he := D.backward v u w n
    rw [← hp,← hz,hr n _ _ (by omega),neg_add_cancel,zero_add] at he
    exact he

/-- Common past at the arrival. Append the common
return word to an arbitrary initial past interval and reindex. -/
theorem arrival_past (hr : A.Reindexes f)
    (hp : f^[n] (D.point (x,y)) = D.point (u,v))
    (hq : f^[n] (D.point (z,y)) = D.point (w,v'))
    (ha : A.agree 0 n (D.point (x,y)) (D.point (z,y))) : v = v' := by
  apply D.injective.2
  rw [← (Prod.mk.inj (D.pair u v)).2,← (Prod.mk.inj (D.pair w v')).2]
  funext j
  rw [A.past_eq,← hp,← hq,hr n _ _ (by omega)]
  have he := A.glue (by omega) (by omega) (D.backward y x z (j+1)) ha
  exact A.mono he (by omega) (by omega) (by omega)

/-- Strip of a word. The first coordinate of the
index is the duration minus one. Its second coordinate labels agreement
on the whole return interval. -/
def strip (D : A.Product X Y) (f : S → S) (i : ℕ × ℕ) : Set X :=
  {x | D.First f x D.base.2 (i.1+1) ∧ D.future x i.1 = i.2}

variable {i j : ℕ × ℕ}

/-- Disjoint strips. One first hit has one length and
one agreement class at that length. -/
theorem unique_word (hx : x ∈ D.strip f i) (hz : x ∈ D.strip f j) : i = j := by
  have he := Nat.succ.inj (IsLeast.unique hx.1 hz.1)
  exact Prod.ext he (hx.2.symm.trans ((congrArg (D.future x) he).trans hz.2))

/-- Agreement on one strip. Agreement through the
whole word does not depend on the chosen past. -/
theorem same_word (hx : x ∈ D.strip f i) (hz : z ∈ D.strip f i) (y : Y) :
    A.agree 0 ((i.1+1:ℕ):ℤ) (D.point (x,y)) (D.point (z,y)) := by
  rw [Nat.cast_succ,← A.future_eq,(Prod.mk.inj (D.pair x y)).1,(Prod.mk.inj (D.pair z y)).1]
  exact hx.2.trans hz.2.symm

end Product
end SectionAgreement
end Flows.Framework
