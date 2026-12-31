module

public import Flows.Framework.Sections.SectionYoung
public import Flows.Framework.Criteria.ContactIteration

/-! # Physical and symbolic contraction over section words -/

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
variable [MeasurableSpace X] [MeasurableSpace Y] {i : ℕ × ℕ}
    {μ : Measure S} {ν : Measure X} {m : Measure Y}
open Filter Topology
open scoped ENNReal
variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    {M : Type*} [MeasurableSpace M] {ψ : BorelFlow M} {P : SectionMap ψ S}
namespace Kept
variable (k : D.Kept P.f ν) (h : D.Equivalent μ ν m)
variable (H : Alignment (k.chart h).rectangle) {g : S → S} {lam C : ℝ}

/-- Past itinerary of a whole word. The common number
of section steps is the sum of the return lengths and dominates the
number of letters. -/
theorem previous (hi : LeftInverse g P.f) (w : List (D.Positive P.f ν)) :
    let B := k.branches h H
    ∃ n : ℕ, w.length ≤ n ∧ ∀ (x : ν.support) (y : Y),
      g^[n] (D.point (x.val,B.prefix w y)) = D.point ((B.back w x).val,y) := by
  intro B
  induction w with
  | nil => exact ⟨0,le_rfl,fun _ _ => rfl⟩
  | cons i w ih =>
    obtain ⟨n,hn,hh⟩ := ih
    refine ⟨n + (i.val.1+1),Nat.add_le_add hn (Nat.succ_pos _),fun x y => ?_⟩
    change g^[n + (i.val.1+1)] (D.point (x.val,(k.word i).past (B.prefix w y))) = _
    rw [iterate_add_apply,← (k.word i).hit,(hi.iterate _)]
    exact hh (k.back i x) y

variable [MetricSpace M]

/-- Physical distance on an unstable plaque. The
past coordinate is held fixed at the section. -/
def distance (D : A.Product X Y) (P : SectionMap ψ S) (ν : Measure X)
    (x z : ν.support) (y : Y) :=
  dist (P.embed (D.point (x.val,y))) (P.embed (D.point (z.val,y)))

/-- Physical contraction. Use (Q2) once for the full
word, so its prefactor is independent of the word length. -/
theorem physical (hi : LeftInverse g P.f) (hl : 0 < lam) (hc : 0 ≤ C)
    (hb : ∀ y x z (n : ℕ),
      dist (P.embed (g^[n] (D.point (x,y)))) (P.embed (g^[n] (D.point (z,y)))) ≤
        C*exp (-lam*n)*dist (P.embed (D.point (x,y))) (P.embed (D.point (z,y)))) :
    Contact.Contracts (k.branches h H) (distance D P ν) C (exp (-lam)) := by
  refine ⟨hc,(exp_pos _).le,exp_lt_one_iff.mpr (neg_lt_zero.mpr hl),?_⟩
  intro w x z y
  obtain ⟨n,hn,he⟩ := k.previous h H hi w
  unfold distance
  rw [← he x,← he z]
  refine (hb _ _ _ n).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  rw [← exp_nat_mul,mul_comm (w.length : ℝ)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hn) (neg_nonpos.mpr hl.le))) hc

end Kept
end Product
end SectionAgreement
end Flows.Framework
