import Flows.Billiards3D.Rectangles.Spacing
import Flows.Billiards3D.Visits.VisitAtoms

/-! # VisitLetters -/

open Billiard3D Set MeasureTheory Filter
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
open Motion
variable {T : Table} {n : ℕ} {u v : Orbit T} {hT : T.FiniteHorizon}

/-- The labels of a central word in the actual lattice lift. -/
abbrev Letters (T : Table) (n : ℕ) :=
  ↥(Finset.Icc (-(n:ℤ)) n) → Polygon.Label T

/-- Letters. -/
def letters (u : Orbit T) (n : ℕ) : Letters T n := fun i => u.ball i

/-- Agree letters. -/
theorem agree_letters (h : u.letters n = v.letters n) :
    Agree u v (Icc (-(n:ℤ)) n) :=
  Polygon.literal_agreement fun i hi => congrFun h ⟨i,Finset.mem_Icc.mpr hi⟩

/-- The lattice displacement of a periodic itinerary. -/
def repeats (u : Orbit T) (n : ℕ) (a : Fin 3 → ℤ) : Prop :=
  ∀ i : ℤ, u.ball (n+i) = move a (u.ball i)

/-- Repeats of return. -/
theorem repeats_of_return (hT : T.FiniteHorizon)
    (h : u.point (periodic hT) n = u.point (periodic hT) 0) :
    ∃ a, u.repeats n a := by
  obtain ⟨a,ha⟩ := lift_unique hT ((u.point_shift (periodic hT) n).trans h).symm
  have he := eq_of_col ha
  refine ⟨a,fun i => ?_⟩
  have hb := translate_ball u a i
  rw [he] at hb
  exact hb

/-- A periodic orbit is determined by its finite word and
lattice displacement. -/
theorem repeats.same {a : Fin 3 → ℤ} (hn : 1 ≤ n) (hu : u.repeats n a)
    (hv : v.repeats n a) (h : u.letters n = v.letters n) :
    ∀ i : ℤ, u.ball i = v.ball i := by
  have aux (k : ℕ) (i : ℤ) (hi : i.natAbs ≤ k) : u.ball i = v.ball i := by
    induction k generalizing i with
    | zero =>
      exact congrFun h ⟨i,Finset.mem_Icc.mpr (by omega)⟩
    | succ k ih =>
      by_cases hip : (n:ℤ) < i
      · have he := ih (i-n) (by omega)
        have he' := (hu (i-n)).trans ((congrArg (move a) he).trans (hv (i-n)).symm)
        rwa [show (n:ℤ)+(i-n) = i by omega] at he'
      by_cases hin : i < -(n:ℤ)
      · have he := (hu i).symm.trans ((ih (n+i) (by omega)).trans (hv i))
        have hf := congrArg Prod.fst he
        have hg := congrArg Prod.snd he
        change (u.ball i).2 + a = (v.ball i).2 + a at hg
        exact Prod.ext hf (add_right_cancel hg)
      exact congrFun h ⟨i,Finset.mem_Icc.mpr (by omega)⟩
  exact fun i => aux _ i le_rfl

/-- All returns at a fixed positive time form a null set.
Sum over the countable words and lattice displacements. -/
theorem null_returns (hT : T.FiniteHorizon) (n : ℕ) (hn : 1 ≤ n) :
    flat (periodic hT) {x | ∃ u : Orbit T, u.point (periodic hT) 0 = x ∧
      u.point (periodic hT) n = x} = 0 := by
  let E (a : Fin 3 → ℤ) (w : Letters T n) :=
    {x | ∃ u : Orbit T, u.repeats n a ∧ u.letters n = w ∧ u.point (periodic hT) 0 = x}

  have hE (a w) : flat (periodic hT) (E a w) = 0 := by
    rcases (E a w).eq_empty_or_nonempty with h|⟨x,u,hu,he,rfl⟩
    · rw [h,measure_empty]
    refine measure_mono_null ?_ (flat_point hT u)
    rintro _ ⟨v,hv,he',rfl⟩
    have hw : ∀ i, u.ball i = v.ball i :=
      repeats.same hn hu hv (he.trans he'.symm)
    obtain ⟨_,_,heq⟩ := Polygon.unique_section hT (periodic hT)
      (Agree.refl u _) (Agree.refl u _)
      (Polygon.literal_agreement (w := u) (u := v) fun i _ => hw i)
      (Polygon.literal_agreement (fun i _ => hw i))
    exact heq 0
  refine measure_mono_null (t := ⋃ a, ⋃ w, E a w) ?_
    (measure_iUnion_null fun a => measure_iUnion_null (hE a))
  rintro _ ⟨u,rfl,h⟩
  obtain ⟨a,ha⟩ := repeats_of_return hT h
  exact mem_iUnion₂.mpr ⟨a,u.letters n,u,ha,rfl,rfl⟩

/-- At every fixed length the union of all zero-mass
tested cylinders has zero measure, by countability of the lifted words. -/
theorem null_words (hT : T.FiniteHorizon) (β : ℝ) (n₀ N : ℕ) :
    flat (periodic hT) {x | ∃ u : Orbit T, u.point (periodic hT) 0 = x ∧
      u.Good β n₀ ∧ flat (periodic hT) (cylinder (periodic hT) u β n₀ N) = 0} = 0 := by
  let E (w : Letters T N) :=
    {x | ∃ u : Orbit T, u.letters N = w ∧ u.point (periodic hT) 0 = x ∧
      u.Good β n₀ ∧ flat (periodic hT) (cylinder (periodic hT) u β n₀ N) = 0}
  have hE (w) : flat (periodic hT) (E w) = 0 := by
    rcases (E w).eq_empty_or_nonempty with h|⟨x,u,he,_,_,hm⟩
    · rw [h,measure_empty]
    refine measure_mono_null ?_ hm
    rintro _ ⟨v,hv,rfl,hg,_⟩
    exact ⟨v,⟨agree_letters (hv.trans he.symm),hg⟩,rfl⟩
  refine measure_mono_null (t := ⋃ w, E w) ?_ (measure_iUnion_null hE)
  rintro _ ⟨u,rfl,h⟩
  exact mem_iUnion.mpr ⟨u.letters N,u,rfl,rfl,h⟩

end Flows.Billiards3D.Section.Orbit
