import Flows.Billiards3D.Towers.JoinPeriodicSteps
import Flows.Billiards3D.Towers.YoungLaw

/-! # Return identities at the two origins on the supported strips -/

open Billiard3D MeasureTheory Set Real Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {A : Block (periodic hT)}
    [MetricSpace A.I] {γ K δ : ℝ} {k : ℕ} {ι : Type}

namespace Block

/-- Supported stable origin. -/
def base (A : Block (periodic hT)) [MetricSpace A.I] (v : A.J)
    (p : A.first.support × A.J) := A.stable v p.1.val p.2

/-- Supported unstable origin. -/
def source (A : Block (periodic hT)) [MetricSpace A.I] (u : A.I) (U : ℝ)
    (p : A.first.support × A.J) := A.unstable u U p.1.val p.2

/-- Origins are Borel. -/
theorem origin_meas (v : A.J) (u : A.I) (U : ℝ) :
    Measurable (A.base v) ∧ Measurable (A.source u U) := by
  obtain ⟨ha,hb⟩ := A.offsets_meas (periodic_lengths hT A) v u U
  have hi : Measurable (fun p : A.first.support × A.J => (p.1.val,p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hp := A.embedded.measurable.comp hi
  have h := (flow hT).measurable.comp ((ha.comp hi).prodMk hp)
  have h' := (flow hT).measurable.comp ((hb.comp hi).prodMk hp)
  simp only [Function.comp_def,Function.uncurry] at h h'
  unfold base source stable unstable
  exact ⟨h,h'⟩

end Block

namespace Branches
variable [MetricSpace A.J] {R : Steps (periodic hT)} (P : Branches A R ι γ k)

/-- Borel clocks and displacement of the origins. -/
theorem clocks_meas (u : A.I) (v : A.J) (U : ℝ) :
    Measurable (P.data u v U).timeS ∧ (∀ i, Measurable ((P.data u v U).timeU i)) ∧
    Measurable (Function.uncurry (P.data u v U).shift) := by
  obtain ⟨hs,ht⟩ := A.times_meas R (periodic_lengths hT A) v u U
  obtain ⟨ha,hb⟩ := A.offsets_meas (periodic_lengths hT A) v u U
  have hi : Measurable (fun p : A.first.support × A.J => (p.1.val,p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  refine ⟨hs.comp measurable_subtype_coe,fun i => ht.comp (P.e_meas i),?_⟩
  have h := (ha.sub hb).comp hi
  simp only [Function.comp_def,Pi.sub_apply] at h
  unfold data Function.uncurry
  exact h

/-- Change of reference time at every supported point. -/
theorem origin (u : A.I) (v : A.J) (U : ℝ) (x : A.first.support) (y : A.J) :
    A.base v (x,y) = (flow hT).act ((P.data u v U).shift x y) (A.source u U (x,y)) := by
  simp only [Block.base,Block.stable,Block.source,Block.unstable,data,
    ← (flow hT).add,sub_add_cancel]

/-- Return on both plaques and equality of the clocks.
Reverse the first return before applying the two origin identities.
The last equality concerns real times even on periodic orbits. -/
theorem clocks (h₂ : A.Q2 δ K) (h₃ : A.Spaced k) (u : A.I) (v : A.J)
    (U : ℝ) (i : ι) (x : A.first.support) (hx : x ∈ P.strip i) (y : A.J) :
    let B := P.data u v U
    (flow hT).act (B.timeS x) (A.base v (x,y)) = A.base v (P.F x,P.e i y) ∧
    (flow hT).act (B.timeU i y) (A.source u U (x,y)) = A.source u U (P.F x,P.e i y) ∧
    B.timeS x = B.timeU i y + B.shift (P.F x) (P.e i y) - B.shift x y := by
  have hh := P.hit i x hx y
  obtain ⟨hn,he⟩ := A.revisit_inv R.next_maps R.prev_next ((P.positive i).trans_eq hh.symm)
  rw [P.revisit i x hx y] at hn he
  have hp := (P.positive i).trans_eq (hn.trans hh).symm
  have h := (A.two_returns R h₂ h₃ u v U _ hp).2.2.2
  rw [he] at h
  exact h

end Branches
end Flows.Billiards3D.Section
