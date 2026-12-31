import Flows.Billiards3D.Transport.PartsRecord

/-! # Inverse distortion on a single child -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {W : StdGraph}

variable {m : StdPair} {ψ : E2 → E2} {u : E2}

/-- Uniform distortion and spatial contraction in one step. -/
theorem single (hT : T.Adm P) {L : ℝ} (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ℓ m : StdPair} {t : ℝ}, T.IsChild P ℓ t m →
      P.IsGenStdPairOf T m → Lip L ℓ →
      ∃ ψ c, Distorted T P ℓ m t C ψ c ∧ ∀ u ∈ m.D, ∀ v ∈ m.D,
        ‖ℓ.pos (ψ u)-ℓ.pos (ψ v)‖ ≤ P.νs P.a * ‖m.pos u-m.pos v‖ := by
  obtain ⟨A,ha,hfree⟩ := free_distortion P hl
  obtain ⟨B,hb,hcol⟩ := collision_distortion T P hl
  refine ⟨max A B,ha.trans (le_max_left _ _),?_⟩
  intro ℓ m t hc hm hL
  obtain ⟨i,z,Ds,st,sub⟩ := hc.exists_starStep hT
  choose! ψ hψ he using sub
  have hξ := hψ 0 hm.graph.zero_mem
  have hR := base_rotation hm he
  have hg {x : E2} (hx : x ∈ m.D) := chart_formula st hm hψ he hx
  have hq (u) (hu : u ∈ m.D) : T.imPos ℓ.toStdGraph t (ψ u) = m.pos u :=
    (congrArg Prod.fst (he _ hu)).symm
  have hp : ∀ u ∈ m.D, ∀ v ∈ m.D,
      ‖ℓ.pos (ψ u)-ℓ.pos (ψ v)‖ ≤ P.νs P.a * ‖m.pos u-m.pos v‖ := by
    intro u hu v hv
    rw [← hq _ hu,← hq _ hv]
    exact (Table.separation_star st.const st.gen st.small₀ st.step st.star).2 _ (hψ _ hv) _ (hψ _ hu)
  have hmem (u) (hu : u ∈ m.D) := st.subset (hψ u hu)
  rcases (st.star.dichotomy st.const st.gen st.small₀ st.step).2 with hf | hit
  · refine ⟨ψ,fun _ => 1,⟨hmem,he,fun _ hu => (hg hu).1,fun _ hu => (hg hu).2.1,
      continuousOn_const,fun _ _ => one_pos,fun _ _ => Or.inl rfl,?_⟩,hp⟩
    intro σ hs u hu v hv _ _
    rw [← (hg hu).2.2,← (hg hv).2.2,← hq _ hu,← hq _ hv]
    exact (hfree st hL hξ (hψ _ hu) (hψ _ hv) hR hf).trans
      (mul_le_mul_of_nonneg_right ((le_div_self ha hs.1 hs.2).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hs.1.le)) (norm_nonneg _))
  have hall := st.colPt_all (show ∃ w ∈ Ds, T.ColBy (ℓ.phase w) t from ⟨_,hξ,hit _ hξ⟩)
  refine ⟨ψ,T.cosAt ℓ.toStdGraph i z ∘ ψ,⟨hmem,he,fun _ hu => (hg hu).1,fun _ hu => (hg hu).2.1,
    (Table.continuousOn_cosAt st.gen).comp (fun _ hu => (hg hu).1.continuousAt.continuousWithinAt)
      hmem,fun _ hu => (hall _ (hψ _ hu)).cos_pos,?_,?_⟩,hp⟩
  · intro u hu
    exact Or.inr ⟨0,t,ℓ.toStdGraph,i,z,ψ u,le_rfl,(zero_add _).le,(Table.flow_zero _).symm,
      hall _ (hψ _ hu),rfl⟩
  intro σ hs u hu v hv h₁ h₂
  rw [← (hg hu).2.2,← (hg hv).2.2,← hq _ hu,← hq _ hv]
  exact (hcol st hL hξ (hψ _ hu) (hψ _ hv) hR hit hs h₁ h₂).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hs.1.le)
      (norm_nonneg _))

end Flows.Billiards3D.Front.Angular.Jacobian
