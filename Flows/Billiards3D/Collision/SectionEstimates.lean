import Flows.Billiards3D.Geometry.Offset
import Flows.Billiards3D.Exchange.Constants
import Flows.Billiards3D.Collision.CollisionEstimates

/-! # SectionEstimates -/

open Billiard3D Flows.Billiards3D.Collision
namespace Flows.Billiards3D.Section

/-- All three estimates of Lemma 20.5 hold at exactly the section
specified in Section 17, subject to qualitative mixing of the collision map. -/
theorem section_estimates (T : Table) (ht : T.FiniteHorizon) (hm : T.Mixing)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) :
    ∃ (P : Params) (w : WParams) (k₀ : ℕ) (C₀ B : ℝ) (Nc : ℕ),
      P.sf = offset T ∧ P.γ = γ ∧ T.Setup P w k₀ C₀ B Nc ∧ Small T P ∧
      ∀ D > (0 : ℝ), ∃ C : ℝ, 1 ≤ C ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Estimates T P w B Nc D C θ := by
  obtain ⟨c,hc,he⟩ := Motion.constants ht (offset_pos ht) (offset_separation ht)
  obtain ⟨P,w,k,C,B,N,e,hγ₀,h,ha⟩ := exists_small_setup_at T hc ht hm hγ hγ'
  exact ⟨P,w,k,C,B,N,(congrArg TableConst.sf e).trans he,hγ₀,h,ha,fun _ hd => estimates h ha hd⟩

end Flows.Billiards3D.Section
