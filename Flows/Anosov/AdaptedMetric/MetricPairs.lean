module

public import Flows.Anosov.AdaptedMetric.MetricSphere

/-! # Simultaneous approximation of values and flow derivatives -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Smoothing
open Flows.Anosov.Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
local notation "TM" => (fun x : M => TangentSpace I₃ x)
local notation "T" => TangentBundle I₃ M

open MeasureTheory

/-- A field of real bilinear forms on tangent spaces. -/
abbrev Forms (M : Type) [MetricSpace M] [ChartedSpace Space M] :=
  ∀ x : M, TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x →L[ℝ] ℝ

/-- Evaluate on both copies of the same vector. -/
def square (q : Forms M) (v : T) : ℝ := q v.1 v.2 v.2

/-- A symmetric form with smooth diagonal. -/
def smooth (q : Forms M) : Prop :=
  letI := A.smooth
  (∀ x v w, q x v w = q x w v) ∧ ContMDiff (I₃).tangent I₁ ∞ (square q)

/-- Energy of the transported vector in a given form. -/
def along (q : Forms M) (z : T) (t : ℝ) :=
  q (A.act t z.1) (A.push t z.1 z.2) (A.push t z.1 z.2)

variable [IsManifold I₃ ∞ M]

/-- Record both the value and first derivative at
time zero. The form need not yet be positive definite. -/
def realizable : Submodule ℝ C(↥(unitVectors A), ℝ × ℝ) where
  carrier := {f | ∃ q : Forms M, smooth A q ∧ ∀ z : unitVectors A,
    square q z.val = (f z).1 ∧ HasDerivAt (along A q z.val) (f z).2 0}
  zero_mem' := by
    refine ⟨0,⟨fun _ _ _ => rfl,contMDiff_const⟩,fun z => ⟨rfl,?_⟩⟩
    exact hasDerivAt_const (0:ℝ) (0:ℝ)
  add_mem' := by
    rintro f g ⟨p,⟨hp,hp'⟩,hf⟩ ⟨q,⟨hq,hq'⟩,hg⟩
    refine ⟨p+q,⟨fun x v w => ?_,hp'.add hq'⟩,fun z =>
      ⟨congrArg₂ (·+·) (hf z).1 (hg z).1, ((hf z).2.add (hg z).2)⟩⟩
    exact congrArg₂ (·+·) (hp x v w) (hq x v w)
  smul_mem' := by
    rintro c f ⟨q,⟨hq,hq'⟩,hf⟩
    refine ⟨c • q,⟨fun x v w => ?_,((contDiff_const.mul contDiff_id :
      ContDiff ℝ ∞ (fun y : ℝ => c * y)).contMDiff.comp hq')⟩,fun z =>
      ⟨congrArg (c*·) (hf z).1,(hf z).2.const_mul c⟩⟩
    exact congrArg (c*·) (hq x v w)

/-- The simultaneous uniform approximations persist
under integration over a fixed finite interval. -/
theorem integral_closed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Submodule ℝ E) {f : ℝ → E} (hf : Continuous f)
    (h : ∀ t, f t ∈ S.topologicalClosure) (a b : ℝ) :
    (∫ t in a..b, f t) ∈ S.topologicalClosure := by
  let W := S.topologicalClosure
  let : CompleteSpace W := S.isClosed_topologicalClosure.completeSpace_coe
  let g := fun t => (⟨f t,h t⟩ : W)
  have hg : Continuous g := hf.subtype_mk h
  have he := W.subtypeL.intervalIntegral_comp_comm (hg.intervalIntegrable (μ := volume) a b)
  exact he.symm ▸ (show W.subtypeL (∫ t in a..b, g t) ∈ W from Subtype.prop _)

end Flows.Anosov.Smoothing
end
