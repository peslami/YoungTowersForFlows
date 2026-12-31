module

public import Flows.Anosov.Equilibrium.AppendixWeakArcs

/-! # Cancellation along the weak stable plaque -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flows.Anosov.Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A} {a t x y j : ℝ}

/-- Changing the strong unstable reference point.
Compare two points of the same unstable arc after a common time translation.
The intermediate logarithmic weight is included at shift zero. -/
theorem reference_cost {r : ℝ} {q w z : M}
    (hw : A.backward.Tracks q w 0 a r) (hz : A.backward.Tracks q z 0 a r)
    (hφ : HolderControl φ α K) (hα : 0 < α) (ha : 0 < a) (hr : 0 ≤ r) (P t : ℝ) :
    A.omegaMinus φ P q (A.act t w) t + A.omegaMinus φ P (A.act t w) (A.act t z) 0 =
      A.omegaMinus φ P q z 0 + A.omegaMinus φ P z (A.act t z) t := by
  obtain ⟨D,hD,h⟩ := inverse_tracking A.backward ha hr 0
  have hi := h _ _ _ le_rfl hw
  rw [neg_zero] at hi
  obtain ⟨E,hE,he⟩ := hi.compose hz ha hD hr
  rw [add_zero] at he
  obtain ⟨S,hS,hs⟩ := he.translated hE (-t)
  simp only [backward_act,neg_neg] at hs
  have ht (p : M) : A.backward.Tracks p (A.act t p) (-t) a 0 := by
    simpa only [backward_act,neg_neg] using A.backward.tracks_act p (-t) a
  obtain ⟨T,hT,hu⟩ := hw.compose (ht w) ha hr le_rfl
  rw [zero_add] at hu
  have h₁ := hu.cocycle hs hφ hα ha hT hS P
  have h₂ := hz.cocycle (ht z) hφ hα ha hr le_rfl P
  rw [add_zero] at h₁
  rw [zero_add] at h₂
  unfold omegaMinus
  rw [neg_zero,← h₁,← h₂]

/-- Three weight factors.
Use the translated stable arc, then the unstable plaque through its point,
then the corresponding unstable center measure. -/
theorem weak_cost (hj : j ∈ labels U) (hx : x ∈ labels U) (hy : y ∈ labels U)
    (hφ : HolderControl φ α K) (hα : 0 < α) (P t : ℝ) :
    let H := outer_origin U
    let b := plaqueTime U j t y
    A.omegaMinus φ P (H.oU 0 y) (A.act t (H.oS j y)) b +
      A.omegaMinus φ P (A.act t (H.oS j y)) (A.act b (H.oU x y)) 0 +
      (A.omegaPlus φ P (H.oU x y) (A.act b (H.oU x y)) b +
        A.omegaPlus φ P (H.oU x 0) (H.oU x y) (-H.D x y)) = boxLog U φ P x y := by
  intro H b
  obtain ⟨a,r,ha,hr,h⟩ := outer_tracking U
  have he := reference_cost (h _ hj _ hy).2 (h _ hx _ hy).2 hφ hα ha hr.le P b
  have hf := A.omega_flow φ P (H.oU x y) b
  rw [stable_point,he,hf.1,hf.2]
  unfold boxLog
  ring

end Flows.Anosov.Equilibrium
