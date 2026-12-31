module

public import Flows.Anosov.Scales.ScalesOneEnd
public import Flows.Anosov.Records.RecordsCircuitContinuous

/-! # Maximizing the circuit over stable intervals -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n : ℕ} {l l' r a b : ℝ}
    {Q : Band P n l} {R : Band P' n l'}
variable {V : Volume M} {h : Reference A V} {L δ B T C η : ℝ}

open Metric
variable {U : Passage.Box A} {I Z : Set ℝ} {c d p q : ℝ}

/-- Circuit maximum.
Record attainment and the lower bound on one interval. -/
def MaximumTime (U : Passage.Box A) (a b p q w : ℝ) :=
  ∃ z ∈ Icc p q, ∃ t ∈ Icc p q, z < t ∧
    w ≤ |(A.coefficients U.b).time a b z t| ∧
    ∀ y ∈ Icc p q, ∀ u ∈ Icc p q,
      |(A.coefficients U.b).time a b y u| ≤ |(A.coefficients U.b).time a b z t|

/-- Attainment.
Use continuity on the product of two compact intervals. -/
theorem maximum_time {w : ℝ} (ha : a ∈ labels U) (hb : b ∈ labels U)
    (hi : Icc p q ⊆ labels U) (hw : 0 < w)
    (h : ∃ z ∈ Icc p q, ∃ t ∈ Icc p q, w ≤ |(A.coefficients U.b).time a b z t|) :
    MaximumTime U a b p q w := by
  obtain ⟨z,hz,t,ht,h'⟩ := h
  let T := (A.coefficients U.b).time a b
  have hc : ContinuousOn (fun x : ℝ × ℝ => |T x.1 x.2|) (Icc p q ×ˢ Icc p q) :=
    ((Records.circuit_on_labels U).comp (s := Icc p q ×ˢ Icc p q) (f := fun x : ℝ × ℝ => ((a,b),x))
      (by fun_prop) (fun _ hx => ⟨⟨ha,hb⟩,hi hx.1,hi hx.2⟩)).abs
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(z,t),hz,ht⟩ hc
  have hl : w ≤ |T x y| := h'.trans (hm (a := (z,t)) ⟨hz,ht⟩)
  have hu (s) (hs : s ∈ Icc p q) (v) (hv : v ∈ Icc p q) : |T s v| ≤ |T x y| :=
    hm (a := (s,v)) ⟨hs,hv⟩
  rcases lt_trichotomy x y with he|he|he
  · exact ⟨x,hx,y,hy,he,hl,hu⟩
  · subst y
    have h₀ : T x x = 0 := by simp [T,Circulation.Form.time]
    rw [h₀,abs_zero] at hl
    exact (hw.not_ge hl).elim
  have hn : T y x = -T x y := by
    unfold T Circulation.Form.time
    rw [intervalIntegral.integral_symm y x]
    rw [intervalIntegral.integral_symm y x]
    ring
  rw [← abs_neg,← hn] at hl
  refine ⟨y,hy,x,hx,he,hl,?_⟩
  intro s hs v hv
  change |T s v| ≤ |T y x|
  rw [hn,abs_neg]
  exact hu s hs v hv

end Flows.Anosov.Scales
