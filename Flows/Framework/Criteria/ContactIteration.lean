module

public import Flows.Framework.Criteria.ContactBands

/-! # Iteration for distance boxes -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.Contact
noncomputable section
open Boxes
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {F : X → X} {ν : Measure X} {m : Measure Y}
    {d : X → X → Y → ℝ} {C c α β b r ρ : ℝ} {P : Set X × Set Y}
    {S : Set (Set X × Set Y)}


open Past
variable {K lam : ℝ} {k : ℕ}

/-- Contraction over words.
The prefactor and the rate are independent of the word. -/
structure Contracts (B : BranchData X Y ι) (d : X → X → Y → ℝ) (K lam : ℝ) : Prop where
  constant : 0 ≤ K
  rate : 0 ≤ lam
  strict : lam < 1
  bound : ∀ w : List ι, ∀ x z y,
    d (B.back w x) (B.back w z) y ≤ K*lam^w.length*d x z (B.prefix w y)

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Grouping a contracting family.
Expand the word of blocks in the same order in the two coordinates. -/
theorem Contracts.block (hc : Contracts B d K lam) (F : X → X) (hk : 0 < k) :
    Contracts (B.block F k) d K (lam^k) := by
  refine ⟨hc.constant,pow_nonneg hc.rate _,pow_lt_one₀ hc.rate hc.strict hk.ne',?_⟩
  intro w x z y
  have he (x : X) : (B.block F k).back w x = B.back (w.map List.ofFn).flatten x := by
    induction w generalizing x with
    | nil => rfl
    | cons i w ih =>
      change (B.block F k).back w (B.back (List.ofFn i) x) = _
      rw [ih]
      simp [BranchData.back,List.foldl_append]
  have hl : (w.map List.ofFn).flatten.length = k*w.length := by
    clear he
    induction w with
    | nil => simp
    | cons i w ih => simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_ofFn,
        ih,List.length_cons,mul_add,mul_one,add_comm]
  rw [he,he,prefix_blocks,← pow_mul,← hl]
  exact hc.bound _ _ _ _

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- A uniform threshold.
The length is chosen before the scale and the box. -/
theorem Contracts.eventually (hc : Contracts B d K lam) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ 2*(K*lam^k)*C ≤ 1 := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.rate hc.strict).const_mul K).const_mul 2
  have he := (ht.mul_const C).eventually (gt_mem_nhds (by simp : 2*(K*0)*C < 1))
  exact ((eventually_gt_atTop 0).and he).mono fun _ h => ⟨h.1,h.2.le⟩

/-- All sufficiently long blocks.
The estimates use the original measures in both coordinates. -/
theorem Scales.blocks [IsFiniteMeasure m] (h : Scales B.shift ν m d C c α β)
    (F : X → X) (hν : ν univ = 1) (hs : Measurable (uncurry B.shift))
    (hc : Contracts B d K lam) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ Conditions (B.block F k) (F^[k]) ν m univ
      (Visits.fullFamily (F^[k]) hν) (2*C) c 1 (1/2) β α := by
  filter_upwards [hc.eventually C] with k hk
  refine ⟨hk.1,Scales.conditions (B := B.block F k) h _ hν hs hk.2
    (mul_nonneg hc.constant (pow_nonneg hc.rate _)) ?_⟩
  intro w x z y
  simpa only [List.length_ofFn,BranchData.block] using hc.bound (List.ofFn w) x z y

end
end Flows.Framework.Contact
