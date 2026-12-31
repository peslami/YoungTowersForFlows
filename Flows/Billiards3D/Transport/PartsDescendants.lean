import Flows.Billiards3D.Transport.PartsCompose

/-! # Uniform inverse distortion over all descendants -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {W : StdGraph}

variable {m : StdPair} {ψ : E2 → E2} {u : E2}

/-- Identity chart. -/
theorem identity (T : Table) (P : Params) (ℓ : StdPair) {C : ℝ} (hc : 0 ≤ C) :
    Distorted T P ℓ ℓ 0 C id (fun _ => 1) := by
  refine ⟨fun _ h => h,fun _ _ => (Table.flow_zero _).symm,fun _ _ => contDiffAt_id,
    ?_,continuousOn_const,fun _ _ => one_pos,fun _ _ => Or.inl rfl,?_⟩
  · intro u _
    rw [fderiv_id]
    exact (show (ContinuousLinearMap.id ℝ E2).det = 1 from LinearMap.det_id) ▸ one_ne_zero
  intro σ hs u _ v _ _ _
  simp only [logJac,fderiv_id,sub_self,abs_zero]
  exact mul_nonneg (div_nonneg hc hs.1.le) (norm_nonneg _)

/-- One constant for all descendants of a Lipschitz front.
The lower bound on the recorded minimum is chosen after the chart and both points. -/
theorem descendants (hT : T.Adm P) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ℓ m : StdPair} {t : ℝ}, T.Descends P ℓ t m →
      P.IsGenStdPairOf T m → Lip L ℓ → ∃ ψ c, Distorted T P ℓ m t C ψ c := by
  have hν := sub_pos.mpr (P.νs_lt_one P.a_pos)
  let D := T.Ccurv P.toTableConst P.b
  let J := max (max 0 L) (D/(1-P.νs P.a))
  have hj : 0 ≤ J := (le_max_left _ _).trans (le_max_left _ _)
  have hL : L ≤ J := (le_max_right _ _).trans (le_max_left _ _)
  have hj' : P.νs P.a*J+D ≤ J := by
    have := (div_le_iff₀ hν).mp (show D/(1-P.νs P.a) ≤ J from le_max_right _ _)
    linarith
  obtain ⟨A,ha,H⟩ := single hT hj
  let C := (A+1)/(1-P.νs P.a)
  have hc : 0 < C := by unfold C; positivity
  have hc' : P.νs P.a*C + A ≤ C := by
    have := (div_le_iff₀ hν).mp (show (A+1)/(1-P.νs P.a) ≤ C from le_rfl)
    linarith
  refine ⟨C,hc,?_⟩
  intro ℓ m t hd hm hb
  have hb' : Lip J ℓ := fun u hu v hv =>
    (hb _ hu _ hv).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  induction hd with
  | refl => exact ⟨_,_,identity T P _ hc.le⟩
  | @child s t l m hd step ih =>
    obtain ⟨φ,c,h⟩ := ih step.gen
    obtain ⟨ψ,d,g,q⟩ := H step hm (lip_invariant hT hj hj' hd step.gen hb')
    have ht : 0 ≤ t := by
      obtain ⟨i,z,Ds,hs,-⟩ := step.sub
      linarith [hs.le_t,P.τmin_pos]
    exact ⟨_,_,Distorted.advance hT hd.time_nonneg ht h g hc.le hc' q⟩

end Flows.Billiards3D.Front.Angular.Jacobian
