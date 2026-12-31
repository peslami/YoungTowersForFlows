module

public import Flows.Framework.Sections.SectionReference
public import Flows.Framework.Towers.BlockReturns

/-! # Lower bounds for the signed clocks on full section words -/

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
open Tower
variable (H : Alignment (k.chart h).rectangle) {c : ℝ}

omit [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] in
/-- Every word occurs. The initial and terminal
futures of a supported word both lie in the support. -/
theorem full_word (w : List (D.Positive P.f ν)) (z : ν.support) :
    ∃ x ∈ wordStrip k.advance k.piece w, k.advance^[w.length] x = z := by
  induction w generalizing z with
  | nil => exact ⟨z,mem_univ _,rfl⟩
  | cons i w ih =>
    obtain ⟨x,hx,he⟩ := ih (k.back i z)
    refine ⟨x,⟨?_,hx⟩,?_⟩
    · change k.advance^[w.length] x ∈ k.piece i
      exact ⟨z,he.symm⟩
    rw [List.length_cons,iterate_succ_apply',he,(k.recover i z).1]

/-- Endpoint corrections. For either clock, only the
initial and terminal changes of origin enter the lower bound. -/
theorem corrections (hc : 0 < c) (ht : ∀ p, c ≤ P.τ p)
    (w : List (D.Positive P.f ν)) (x : ν.support) (hx : x ∈ wordStrip k.advance k.piece w)
    (y : Y) :
    let B := k.branches h H
    let p := (k.advance^[w.length] x,B.prefix w y)
    w.length*c + H.A p - H.A (x,y) ≤ elapsed k.advance B.timeS w.length x ∧
    w.length*c + H.U p - H.U (x,y) ≤ B.wordTime w y := by
  let B := k.branches h H
  induction w with
  | nil => simp [BranchData.prefix,elapsed,BranchData.wordTime]
  | cons i w ih =>
    let z := k.advance^[w.length] x
    let v := B.prefix w y
    have hz : z ∈ k.piece i := hx.1
    have ha : c ≤ (k.chart h).rectangle.t (z,v) := (k.chart h).time_lower hc ht i z hz v
    obtain ⟨hs,hu⟩ := H.formulas i z hz v
    unfold RectangleReturn.adjusted at hs hu
    rw [(k.chart h).rectangle.branch i z hz v] at hs hu
    obtain ⟨h₁,h₂⟩ := ih hx.2
    dsimp only
    rw [List.length_cons,Nat.cast_succ,iterate_succ_apply',elapsed_last,BranchData.wordTime]
    change (w.length+1:ℝ)*c + H.A (k.advance z,B.stable i v) - H.A (x,y) ≤
      elapsed k.advance B.timeS w.length x + H.timeS z ∧
      (w.length+1:ℝ)*c + H.U (k.advance z,B.stable i v) - H.U (x,y) ≤
      B.wordTime w y + H.timeU i v
    change w.length*c + H.A (z,v) - H.A (x,y) ≤ elapsed k.advance B.timeS w.length x at h₁
    change w.length*c + H.U (z,v) - H.U (x,y) ≤ B.wordTime w y at h₂
    change H.timeS z = _ + H.A (k.advance z,B.stable i v) - _ at hs
    change H.timeU i v = _ + H.U (k.advance z,B.stable i v) - _ at hu
    constructor <;> linarith only [ha,h₁,h₂,hs,hu]

/-- Uniform lower bounds. The block length is chosen
before either the departure future or the unstable word and its past. -/
theorem long_clocks (hc : 0 < c) (ht : ∀ p, c ≤ P.τ p) :
    ∀ᶠ n : ℕ in atTop,
      (∀ x ∈ ⋃ w, blockStrip k.advance k.piece n w, 1 ≤ elapsed k.advance H.timeS n x) ∧
      (∀ w : Fin n → D.Positive P.f ν, ∀ y, 1 ≤ (k.branches h H).wordTime (List.ofFn w) y) := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((1+2*(H.K+|H.offset|))/c)
  filter_upwards [eventually_ge_atTop j] with n hn
  have he := (div_lt_iff₀ hc).mp (hj.trans_le (Nat.cast_le.mpr hn))
  constructor
  · intro x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    have hh := (k.corrections h H hc ht (List.ofFn w) x hw H.y₀).1
    rw [List.length_ofFn] at hh
    let p := (k.advance^[n] x,(k.branches h H).prefix (List.ofFn w) H.y₀)
    change 1 ≤ elapsed k.advance (k.branches h H).timeS n x
    linarith only [hh,he,(abs_le.mp (H.bounds p).1).1,
      (abs_le.mp (H.bounds (x,H.y₀)).1).2,abs_nonneg H.offset]
  intro w y
  obtain ⟨x,hx,_⟩ := k.full_word (List.ofFn w) H.x₀
  have hh := (k.corrections h H hc ht (List.ofFn w) x hx y).2
  rw [List.length_ofFn] at hh
  let p := (k.advance^[n] x,(k.branches h H).prefix (List.ofFn w) y)
  linarith only [hh,he,(abs_le.mp (H.bounds p).2.1).1,(abs_le.mp (H.bounds (x,y)).2.1).2]

end Kept
end Product
end SectionAgreement
end Flows.Framework
