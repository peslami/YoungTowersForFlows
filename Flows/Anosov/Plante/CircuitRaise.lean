module

public import Flows.Anosov.Plante.CircuitLine
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Construction of the strong lifts of coordinate segments -/

@[expose] public section
open Manifold Bundle Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace Flows.Anosov.Flow

local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M) (b : Chart M)

/-- Height along a lifted side.
Subtract the oriented integral up to the current parameter. -/
def height (u v : ℝ × ℝ) (t s : ℝ) := t - ∫ a in (0:ℝ)..s, A.along b u v a

/-- Final height.
Evaluate the height at the far endpoint. -/
def advance (u v : ℝ × ℝ) (t : ℝ) := A.height b u v t 1

/-- Lift inside the box.
Require continuity of the integrand and membership of the entire lift in the chart target. -/
structure Inside (u v : ℝ × ℝ) (t : ℝ) : Prop where
  cont : ContinuousOn (A.along b u v) (Icc 0 1)
  stays : ∀ s ∈ Icc (0:ℝ) 1, (side u v s,A.height b u v t s) ∈ b.target

variable {A b} {u v : ℝ × ℝ} {s t : ℝ}

/-- Derivative of the lifted height.
Use the fundamental theorem of calculus within the closed interval. -/
theorem Inside.height_derivative (h : A.Inside b u v t) (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (A.height b u v t) (-A.along b u v s) (Icc 0 1) s := by
  have := Fact.mk hs
  refine HasDerivWithinAt.const_sub t ?_
  apply intervalIntegral.integral_hasDerivWithinAt_right
  · exact (h.cont.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
  · exact h.cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
  · exact h.cont s hs

/-- Regularity up to the endpoints.
Use continuity of the derivative on the whole parameter interval. -/
theorem Inside.regular (h : A.Inside b u v t) :
    ContDiffOn ℝ 1 (A.height b u v t) (Icc 0 1) := by
  rw [contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one]
  refine ⟨fun _ hs => (h.height_derivative hs).differentiableWithinAt,?_⟩
  exact h.cont.neg.congr (fun s hs =>
    (h.height_derivative hs).derivWithin (uniqueDiffOn_Icc_zero_one _ hs))

/-- Velocity of a lifted segment.
Differentiate the curve in inverse coordinates. -/
theorem Adapted.velocity (hb : A.Adapted b) {T : ℝ → ℝ} {r : ℝ}
    (ht : HasDerivAt T r s) (hp : (side u v s,T s) ∈ b.target) :
    let γ := fun a => b.symm (side u v a,T a)
    chartVector b (γ s) (mfderiv I₁ I₃ γ s 1) = (v-u,r) := by
  intro γ
  have hf := (side_deriv u v s).hasFDerivAt.prodMk ht.hasFDerivAt
  have hm := mfderiv_comp_apply s (hb.back hp)
    (mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt) 1
  rw [mfderiv_eq_fderiv,hf.fderiv] at hm
  have hh : mfderiv I₁ I₃ γ s 1 =
      mfderiv Iᶜ I₃ b.symm (side u v s,T s) (v-u,r) := by
    refine hm.trans ?_
    change mfderiv Iᶜ I₃ b.symm (side u v s,T s) ((1:ℝ) • (v-u),(1:ℝ) • r) = _
    rw [one_smul,one_smul]
  rw [hh]
  exact hb.right hp (v-u,r)

/-- Strong tangent condition.
The choice of height forces the tangent into the kernel of the form. -/
theorem Inside.strong (h : A.Inside b u v t) (hb : A.Adapted b)
    {L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
    (hl : ∀ p ∈ b.source, ∀ w, A.θ p w = 0 → (Adapted.chartVector b p w).1 = v-u → w ∈ L p) :
    StrongSide b L (b.symm (u,t)) (b.symm (v,A.advance b u v t)) u v := by
  let T := A.height b u v t
  let γ := fun a => b.symm (side u v a,T a)
  refine ⟨γ,?_,?_,?_,?_,?_⟩
  · simp [γ,T,height,side]
  · simp [γ,T,advance,side]
  · have hc : ContDiff ℝ 1 (side u v) := by
      unfold side
      fun_prop
    exact hb.2.2.1.comp (hc.contDiffOn.prodMk h.regular).contMDiffOn h.stays
  · intro a ha
    refine ⟨b.map_target (h.stays a ha),?_⟩
    exact congrArg Prod.fst (b.right_inv (h.stays a ha))
  · intro a ha
    have ht := (h.height_derivative (Ioo_subset_Icc_self ha)).hasDerivAt
      (Icc_mem_nhds ha.1 ha.2)
    have hp := h.stays a (Ioo_subset_Icc_self ha)
    apply hl _ (b.map_target hp)
    · exact (hb.segment (γ := γ) ht hp EventuallyEq.rfl).trans (add_neg_cancel _)
    · exact congrArg Prod.fst (hb.velocity ht hp)

/-- Unstable lift.
Hold the stable coordinate fixed. -/
theorem Inside.unstable (h : A.Inside b u v t) (hb : A.Adapted b) (he : v.2 = u.2) :
    StrongSide b A.unstable (b.symm (u,t)) (b.symm (v,A.advance b u v t)) u v := by
  apply h.strong hb
  intro p hp w hw hv
  exact (hb.unstable hp).mpr ⟨hw,by rw [hv,Prod.snd_sub,he,sub_self]⟩

/-- Stable lift.
Hold the unstable coordinate fixed. -/
theorem Inside.stable (h : A.Inside b u v t) (hb : A.Adapted b) (he : v.1 = u.1) :
    StrongSide b A.stable (b.symm (u,t)) (b.symm (v,A.advance b u v t)) u v := by
  apply h.strong hb
  intro p hp w hw hv
  exact (hb.stable hp).mpr ⟨hw,by rw [hv,Prod.fst_sub,he,sub_self]⟩

end Flows.Anosov.Flow
