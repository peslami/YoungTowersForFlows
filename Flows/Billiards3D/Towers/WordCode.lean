import Flows.Billiards3D.Towers.WordAction

/-! # Countable first-return words and their measurable strips -/

open Set Billiard3D Real MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam γ K : ℝ} {n₀ N k n : ℕ}
    (d : Coded S z β n₀ N C lam) (R : Steps S)

/-- Finite word. Include both endpoint symbols. -/
abbrev ReturnWord (T : Table) := Σ n : ℕ, Fin (n+1) → Polygon.Label T

/-- Return index and finite prefix at a fixed past.
The zero index marks a future with no return. -/
def codeAt (v : d.block.J) (x : d.block.I) : ReturnWord T :=
  ⟨d.block.hit R.next (x,v),fun i => d.future x i.val⟩

/-- Test for a specified word. -/
theorem code_iff (v : d.block.J) (x : d.block.I) (w : ReturnWord T) :
    d.codeAt R v x = w ↔ d.block.hit R.next (x,v) = w.1 ∧
      ∀ i : Fin (w.1+1), d.future x i.val = w.2 i := by
  rcases w with ⟨n,f⟩
  unfold codeAt
  generalize d.block.hit R.next (x,v) = m
  constructor
  · intro h
    have hm : m = n := congrArg Sigma.fst h
    subst m
    exact ⟨rfl,congrFun (eq_of_heq (Sigma.mk.inj h).2)⟩
  rintro ⟨h,hf⟩
  change m = n at h
  subst m
  exact congrArg (Sigma.mk n) (funext hf)

/-- Changing the reference past. -/
theorem code_independent (h₃ : d.block.Spaced k) (v y : d.block.J) (x : d.block.I) :
    d.codeAt R v x = d.codeAt R y x :=
  (d.code_iff R v x _).mpr ⟨(d.block.common_future R h₃ x v y).1,fun _ => rfl⟩

/-- Full strip before restriction to the support. -/
def strip (v : d.block.J) (w : ReturnWord T) : Set d.block.I :=
  {x | d.codeAt R v x = w}

/-- Borel measurability of each strip. -/
theorem strip_meas (v : d.block.J) (w : ReturnWord T) :
    MeasurableSet (d.strip R v w) := by
  have he : d.strip R v w = {x | d.block.hit R.next (x,v) = w.1} ∩
      ⋂ i : Fin (w.1+1), {x | d.future x i.val = w.2 i} := by
    ext x
    simpa only [mem_inter_iff,mem_iInter,mem_ofPred_eq,strip] using d.code_iff R v x w
  rw [he]
  have hm : Measurable (fun x : d.block.I => (x,v)) := measurable_id.prodMk measurable_const
  exact (measurableSet_eq_fun ((d.block.hit_meas R.next_mass.measurable).comp hm)
    measurable_const).inter (MeasurableSet.iInter fun i =>
      measurableSet_eq_fun ((d.symbol_measurable i.val).comp hm) measurable_const)

/-- Agreement inside a strip. -/
theorem strip_prefix {v : d.block.J} {x x' : d.block.I} {w : ReturnWord T}
    (hx : x ∈ d.strip R v w) (hx' : x' ∈ d.strip R v w) :
    ∀ i : ℕ, i ≤ w.1 → d.future x i = d.future x' i := by
  intro i hi
  let j : Fin (w.1+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  exact ((d.code_iff R v x w).mp hx).2 j |>.trans (((d.code_iff R v x' w).mp hx').2 j).symm

/-- The first return index on the full strip. -/
theorem strip_hit (h₃ : d.block.Spaced k) {v : d.block.J} {x : d.block.I}
    {w : ReturnWord T} (hx : x ∈ d.strip R v w) (y : d.block.J) :
    d.block.hit R.next (x,y) = w.1 :=
  (d.block.common_future R h₃ x y v).1.trans (((d.code_iff R v x w).mp hx).1)

end Flows.Billiards3D.Section.Coded
