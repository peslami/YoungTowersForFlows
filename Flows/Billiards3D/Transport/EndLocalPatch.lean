import Flows.Billiards3D.Transport.SmoothExtension
import Flows.Billiards3D.Transport.EndLocalReturn

/-! # The angular derivative at the shifted return -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard Smoothing
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {H : J → ℝ} {V : X → E3 → ℝ}

/-- Space and time at the next section. -/
def nextSection (T : Table) (P : Params) (a : J) : J :=
  (T.Fb P.sf a.1,a.2+T.tau1 a.1+P.sf)

/-- Fixed-duration first variation.
Use the actual collision time only after differentiation. -/
def response (T : Table) (P : Params) (H : J → ℝ)
    (i : Fin T.k) (z : Fin 3 → ℤ) (a : J) (w : E3) :=
  fderiv ℝ H (nextSection T P a)
    (fderiv ℝ (flowOne (T.ctr i z) (T.radius i) (T.tau1 a.1+P.sf)) a.1 (0,w),0)

/-- An unambiguous derivative on the section.
The first obstacle determines the derivative at every admissible point. -/
theorem response_on (ha : T.Adm P) (h : EndLocal.Slice T P initial t σ K) (H : J → ℝ) :
    ∃ R : J → E3 → ℝ, ∀ a ∈ K, ∀ i z, T.IsCol a.1 i z (T.tau1 a.1) →
      R a = response T P H i z a := by
  have he (a : J) : ∃ v : E3 → ℝ, a ∈ K → ∀ i z, T.IsCol a.1 i z (T.tau1 a.1) →
      v = response T P H i z a := by
    by_cases hx : a ∈ K
    · obtain ⟨i,z,hz⟩ := isCol_tau1 (ha.const.flight _ (EndLocal.regular ha h hx).1).1
      refine ⟨response T P H i z a,fun _ j w hj => ?_⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (obstacle_unique hz.2.1 hj.2.1)
      rfl
    exact ⟨0,fun hm => (hx hm).elim⟩
  exact Classical.axiomOfChoice he

/-- Free tangent cancellation.
The variable return time contributes only the outgoing free tangent,
which is annihilated by the derivative of the next test. -/
theorem compose_at {f : J → J} (hf : DifferentiableAt ℝ f a)
    (hh : ContDiff ℝ 1 H) (hv : FlatAt H (f a))
    (hz : fderiv ℝ f a ((a.1.2,0),1) = 0)
    {w : E3} {v : X} {r : ℝ}
    (he : fderiv ℝ f a ((0,w),0) = (v,0) + r • (((f a).1.2,0),1)) :
    FlatAt (H ∘ f) a ∧ angularTest (H ∘ f) a w = fderiv ℝ H (f a) (v,0) := by
  unfold Smoothing.FlatAt angularTest at *
  rw [fderiv_comp a (hh.differentiable one_ne_zero _) hf]
  simp only [ContinuousLinearMap.comp_apply,hz,map_zero,he,map_add,map_smul,hv,smul_zero,add_zero,
    and_self]

end Flows.Billiards3D.Front.Rotation.Transport
