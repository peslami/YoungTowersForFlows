import Flows.Billiards3D.Transport.PartsFreeGap

/-! # The actual inverse map of a child chart -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {W : StdGraph}

variable {m : StdPair} {ψ : E2 → E2} {u : E2}

/-- Log density coming from an inverse parameter map. -/
def logJac (ψ : E2 → E2) (u : E2) := Real.log |(fderiv ℝ ψ u).det|

/-- Chain rule for chart determinants. -/
theorem det_comp {φ : E2 → E2} (hφ : DifferentiableAt ℝ φ (ψ u))
    (hψ : DifferentiableAt ℝ ψ u) :
    (fderiv ℝ (φ ∘ ψ) u).det = (fderiv ℝ φ (ψ u)).det * (fderiv ℝ ψ u).det := by
  rw [fderiv_comp u hφ hψ]
  exact LinearMap.det_comp _ _

/-- Rotation at the chart center. -/
theorem base_rotation (hm : P.IsGenStdPairOf T m)
    (he : ∀ v ∈ m.D, m.phase v = T.flow t (ℓ.phase (ψ v))) :
    m.rot e3 = T.imVel ℓ.toStdGraph t (ψ 0) :=
  (hm.graph.smallLeaf P.a_pos.le).vel_zero.symm.trans
    (congrArg Prod.snd (he _ hm.graph.zero_mem))

/-- Inverse chart formula from the phase relation.
The chart is based at the image of the origin of the child. -/
theorem chart_formula (st : T.StarStep P ℓ t i z Ds) (hm : P.IsGenStdPairOf T m)
    (hψ : ∀ v ∈ m.D, ψ v ∈ Ds) (he : ∀ v ∈ m.D, m.phase v = T.flow t (ℓ.phase (ψ v)))
    (hu : u ∈ m.D) :
    ContDiffAt ℝ 1 ψ u ∧ (fderiv ℝ ψ u).det ≠ 0 ∧
    inverseLog T ℓ t m.rot (ψ 0) (ψ u) = logJac ψ u := by
  let φ := T.Fu ℓ.toStdGraph t m.rot (ψ 0)
  have h0 : (0:E2) ∈ m.D := hm.graph.zero_mem
  have h₁ (v) (hv : v ∈ m.D) : T.imPos ℓ.toStdGraph t (ψ v) = m.pos v :=
    (congrArg Prod.fst (he v hv)).symm
  have h₂ : φ ∘ ψ =ᶠ[𝓝 u] id := by
    filter_upwards [hm.graph.mem_nhds hu] with v hv
    change projE (m.rot.symm (T.imPos ℓ.toStdGraph t (ψ v) -
      T.imPos ℓ.toStdGraph t (ψ 0))) = v
    rw [h₁ _ hv,h₁ _ h0,m.pos_sub]
    simp [projE_e3]
  have hd : DifferentiableAt ℝ φ (ψ u) :=
    (st.contDiffAt_Fu (R := m.rot) (ξ₀ := ψ 0) (hψ _ hu)).differentiableAt one_ne_zero
  have hR := base_rotation hm he
  have hξ := hψ _ h0
  have hw : u ∈ φ '' Ds := ⟨_,hψ _ hu,h₂.self_of_nhds⟩
  have hy : ψ =ᶠ[𝓝 u] T.Ups ℓ.toStdGraph t m.rot (ψ 0) Ds := by
    filter_upwards [hm.graph.mem_nhds hu,h₂] with v hv hv'
    have eq : φ (ψ v) = v := hv'
    exact (st.Ups_Fu hξ hR (hψ v hv)).symm.trans (congrArg _ eq)
  have hp := ((st.diffeo hξ hR).2.2 u hw).congr_of_eventuallyEq hy
  refine ⟨hp,?_⟩
  have h₃ := det_comp hd (hp.differentiableAt one_ne_zero)
  rw [h₂.fderiv_eq,fderiv_id] at h₃
  have h₄ : (fderiv ℝ φ (ψ u)).det * (fderiv ℝ ψ u).det = 1 := h₃.symm.trans LinearMap.det_id
  have h₅ := right_ne_zero_of_mul_eq_one h₄
  refine ⟨h₅,?_⟩
  have h₆ : (fderiv ℝ ψ u).det = (fderiv ℝ φ (ψ u)).det⁻¹ := eq_inv_of_mul_eq_one_right h₄
  rw [logJac,h₆,abs_inv]
  rfl

end Flows.Billiards3D.Front.Angular.Jacobian
