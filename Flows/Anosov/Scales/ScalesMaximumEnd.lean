module

public import Flows.Anosov.Scales.ScalesWitnessExists
public import Flows.Anosov.Scales.ScalesMaximumTime

/-! # Maximum form of the circuit estimates -/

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

/-- Transport in maximum form.
Require an attained maximum for each qualifying target band. -/
def CarriesMaximum (P : Parameters A) (v : Reference A V) (δ : ℝ) :=
  ∀ l > 0, ∀ w > 0, ∀ B T : ℝ, ∃ c > 0, ∃ ε > 0,
    ∀ n (Q : Band P n l), Q.forward v B δ T → w ≤ Q.d-Q.c → Q.b-Q.a < ε →
      MaximumTime Q.U Q.a Q.b Q.c Q.d (c*(Q.b-Q.a))

/-- Attained maximum after transport.
Apply the compact interval argument to the detected circuit. -/
theorem Carries.maximum (hc : Carries P h δ) : CarriesMaximum P h δ := by
  intro l hl w hw B T
  obtain ⟨c,hc',ε,hε,h₁⟩ := hc l B T l hl w hw
  refine ⟨c,hc',ε,hε,?_⟩
  intro n Q hg hq he
  have hd := h₁ n Q hg Q.a Q.b Q.c Q.d Q.hor Subset.rfl he Subset.rfl hq Q.reached
  have hi := Q.inner.trans (inner_labels Q.U)
  refine maximum_time (hi (left_mem_Icc.mpr Q.hor.le)) (hi (right_mem_Icc.mpr Q.hor.le))
    (Q.stable.trans (inner_labels Q.U)) (mul_pos hc' (sub_pos.mpr Q.hor)) ?_
  unfold Band.detects at hd
  rwa [abs_of_pos (sub_pos.mpr Q.hor)] at hd

/-- One-sided maximum bounds.
Use the smaller interval for the maximum and the larger one for the upper estimate. -/
def EndBounds (U : Passage.Box A) (I Z : Set ℝ) (c d p q η : ℝ) :=
  ∃ L > 0, ∃ C > 0, ∃ ε > 0, ∀ a b : ℝ, a < b →
    Icc a b ⊆ I → (Icc a b ∩ Z).Nonempty → b-a < ε →
    MaximumTime U a b p q (L*(b-a)) ∧
    ∀ z ∈ Icc c d, ∀ t ∈ Icc c d,
      |(A.coefficients U.b).time a b z t| ≤ C * (b-a) * |t-z|^η

/-- Conversion of one-sided bounds.
Pass from a lower bound on one value to the attained maximum. -/
theorem OneEnd.maximum (ho : OneEnd U I Z c d p q η)
    (hi : I ⊆ ball (0:ℝ) U.r) (hj : Icc p q ⊆ ball (0:ℝ) U.r) :
    EndBounds U I Z c d p q η := by
  obtain ⟨L,hL,C,hC,ε,hε,h⟩ := ho
  refine ⟨L,hL,C,hC,ε,hε,?_⟩
  intro a b hab hu hz he
  obtain ⟨hf,hg⟩ := h a b hab hu hz he
  have ha := (hu.trans hi).trans (inner_labels U)
  exact ⟨maximum_time (ha (left_mem_Icc.mpr hab.le)) (ha (right_mem_Icc.mpr hab.le))
    (hj.trans (inner_labels U)) (mul_pos hL (sub_pos.mpr hab)) hf,hg⟩

end Flows.Anosov.Scales
