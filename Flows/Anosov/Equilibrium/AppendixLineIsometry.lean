module

public import Flows.Anosov.Equilibrium.AppendixGlobalLine
public import Flows.Anosov.Equilibrium.AppendixUniformChord

/-! # Changes of origin and orientation on an unstable line -/

@[expose] public section
open Set Manifold Filter Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a : ℝ} {D E : LeafDistance A ℝ a} {x y : ℝ}

/-- Unit velocity at every parameter.
Apply regularity to an interval starting at the given parameter. -/
theorem UnitLine.unitAt (h : D.UnitLine) (x : ℝ) : A.UnitAt D.point x :=
  let hs := h.regular x _ (lt_add_one x)
  let hi := left_mem_Icc.mpr (lt_add_one x).le
  ⟨hs.smooth _ hi,hs.tangent _ hi,h.speed x⟩

/-- Injectivity of the complete line.
Contract into the uniform chord scale, where coincidence forces zero length. -/
theorem UnitLine.injective (h : D.UnitLine) (ha : 0 < a) : Function.Injective D.point := by
  intro x y he
  obtain ⟨δ,hδ,g⟩ := line_chord (a := a) A
  obtain ⟨t,ht,ht'⟩ := contraction_time ha (dist x y) hδ
  have hs := D.contract (-t) 0 (neg_nonpos.mpr ht) x y
  rw [D.initial,zero_sub,neg_neg] at hs
  have hl := g D h (-t) x y (hs.trans_lt ht')
  rw [he,dist_self,mul_zero,h.length] at hl
  have hm : StrictMono (A.arcCoord (A.act (-t) ∘ D.point) 0) := by
    apply strictMono_of_deriv_pos
    intro z
    rw [(h.deriv_at (-t) z).deriv]
    exact A.factor_pos A.unstable_line _ _
  exact hm.injective (dist_eq_zero.mp (le_antisymm hl dist_nonneg))

/-- Changing the origin and the sign.
Matching one point and the orientation identifies the entire parametrization. -/
theorem UnitLine.align (h : D.UnitLine) (g : E.UnitLine) (he : D.point x = E.point y) :
    ∃ (e : ℝ ≃ₜ ℝ) (d : ℝ), |d| = 1 ∧ (∀ z, HasDerivAt e d z) ∧
      ∀ z, E.point (e z) = D.point z := by
  have hs (q : M) (v : TangentSpace I₃ q) (hq : q = E.point y) (ht : v ∈ A.unstable q)
      (hu : A.len q v = 1) : ∃ d : ℝ, |d| = 1 ∧ d • curveVelocity E.point y = v := by
    subst q
    exact unit_sign _ v (g.unitAt y).tangent (g.unitAt y).unit ht hu
  obtain ⟨d,hd,hv⟩ := hs _ _ he (h.unitAt x).tangent (h.unitAt x).unit
  have hn : d ≠ 0 := abs_pos.mp (hd.symm ▸ one_pos)
  let e : ℝ ≃ₜ ℝ := {
    toFun := fun z => d*(z-x)+y
    invFun := fun w => (w-y)/d+x
    left_inv := by intro z; simp [hn]
    right_inv := by intro w; dsimp only; rw [add_sub_cancel_right,mul_div_cancel₀ _ hn,sub_add_cancel]
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have hf : ContDiff ℝ 1 e := by change ContDiff ℝ 1 (fun z => d*(z-x)+y); fun_prop
  have hg (z : ℝ) : HasDerivAt e d z := by
    change HasDerivAt (fun z => d*(z-x)+y) d z
    simpa only [mul_one] using (((hasDerivAt_id' z).sub_const x).const_mul d).add_const y
  have ht (z : ℝ) := unit_change (g.unitAt (e z)).smooth (g.unitAt (e z)).tangent
    hf.contDiffAt (hg z) (by rw [hd,g.speed,one_mul])
  have hx : e x = y := by change d*(x-x)+y = y; simp
  refine ⟨e,d,hd,hg,?_⟩
  have hl := global_line (fun z => (ht z).1) h.unitAt
    (show (E.point ∘ e) x = D.point x by rw [Function.comp_apply,hx,he])
    (by rw [(ht x).2,hx]; exact hv)
  exact congrFun hl

end Flows.Anosov.Flow.LeafDistance
