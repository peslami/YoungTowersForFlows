import Flows.Billiards3D.Transport.PartsRelative
import Flows.Billiards3D.Fronts.FrontMove

/-! # Contraction in the original chart -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {W : StdGraph}

variable {m : StdPair} {ψ : E2 → E2} {u : E2}

variable {C : ℝ} {c : E2 → ℝ}

/-- Physical nonexpansion of a composite inverse. -/
theorem nonexpanding (hT : T.Adm P) (hd : T.Descends P ℓ t m) :
    ∃ φ : E2 → E2, ∀ u ∈ m.D, φ u ∈ ℓ.D ∧ m.phase u = T.flow t (ℓ.phase (φ u)) ∧
      ∀ v ∈ m.D, ‖ℓ.pos (φ u)-ℓ.pos (φ v)‖ ≤ ‖m.pos u-m.pos v‖ := by
  induction hd with
  | refl => exact ⟨id,fun u hu => ⟨hu,(Table.flow_zero _).symm,fun _ _ => le_rfl⟩⟩
  | @child s t l m hd step ih =>
    obtain ⟨φ,hφ⟩ := ih
    obtain ⟨Y,hY⟩ := step.exists_origin hT
    have ht : 0 ≤ t := by
      obtain ⟨i,z,Ds,hs,-⟩ := step.sub
      linarith [hs.le_t,P.τmin_pos]
    refine ⟨φ ∘ Y,fun u hu => ?_⟩
    obtain ⟨hy,he,hb⟩ := hY u hu
    obtain ⟨hx,hf,hg⟩ := hφ _ hy
    refine ⟨hx,?_,fun v hv => (hg _ (hY _ hv).1).trans (hb v hv)⟩
    rw [he,hf,Function.comp_apply,Table.flow_add_const hT.const (x := ℓ.phase _)
      (ℓ.norm_vel _) hd.time_nonneg ht]

/-- Inverse coordinate Lipschitz constant independent of depth. -/
theorem Distorted.coord_bound (h : Distorted T P ℓ m t C ψ c)
    (hT : T.Adm P) (hl : T.IsPre P ℓ) (hd : T.Descends P ℓ t m)
    (hm : P.IsGenStdPairOf T m) {u v : E2} (hu : u ∈ m.D) (hv : v ∈ m.D) :
    ‖ψ u-ψ v‖ ≤ 2*‖u-v‖ := by
  obtain ⟨φ,hφ⟩ := nonexpanding hT hd
  have he (x) (hx : x ∈ m.D) : ψ x = φ x :=
    ℓ.phase_injective (hT.flow_inj (hl.mem_Omega hT (h.mem _ hx))
      (hl.mem_Omega hT (hφ _ hx).1) hd.time_nonneg ((h.phase _ hx).symm.trans (hφ _ hx).2.1))
  rw [he _ hu,he _ hv]
  exact (ℓ.norm_sub_le_norm_pos_sub _ _).trans (((hφ _ hu).2.2 _ hv).trans
    ((hm.graph.smallLeaf P.a_pos.le).norm_pos_sub_le hv hu))

end Flows.Billiards3D.Front.Angular.Jacobian
