import Flows.Billiards3D.Transport.TransportPullback
import Flows.Billiards3D.Transport.PartsTangent

/-! # Tangential coefficients on a retained chart -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open History Guard Angular
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3

namespace Disk
variable {D : Disk} {k : ℕ} {p : Label}

variable {U : Bounds} {i : Fin D.T.k} {z : Fin 3 → ℤ}

variable {l L R : ℝ} {m : StdPair} {ψ : E2 → E2} {x : E2} {V : Set E2}

local notation "Map" => E3 →L[ℝ] E2
variable {S : Set E2} {ρ : E2 → Map}

open Angular.Reflection

/-- The width at the current impact controls its cosine. -/
theorem Ready.cosine (h : D.Ready U) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hc : p ∈ D.live (k+1))
    (hi : D.T.IsCol (D.pos k p) i z (D.T.tau1 (D.pos k p))) :
    width D.δ D.e D.θ k ≤ -⟪(D.pos k p).2,(hit hi).normal⟫ := by
  have ho := (h.omega hc.1 hl k).1
  have hp := (h.width_range k).1
  have hκ : D.P.κ ≤ (D.T.radius i)⁻¹ := (le_inv_comm₀ D.P.κ_pos (D.T.radius_pos i)).mpr
    (h.adm.const.radius_le i)
  have hs := (width_le h.radius.1 h.aperture.1 h.decay k).1.trans (h.small.trans (min_le_right _ _))
  refine (Real.mul_self_sqrt hp.le).ge.trans ((mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_iff.mpr ⟨D.P.κ_pos.le,hs⟩).trans hκ) (Real.sqrt_nonneg _)).trans ?_)
  exact (incidence hp ho.2.1 (hit hi) (h.adm.const.flight _ ho).2 (hc.2.2 k (Nat.lt_succ_self _))).2

/-- A single coefficient field throughout one chart. -/
theorem block_coefficient (U : Bounds) (hL : 0 ≤ L) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {D : Disk}, D.Ready U → ∀ {l : ℝ}, l ∈ Ioo (0:ℝ) 1 →
    ∀ {k ψ V}, D.Block U L l k ψ V → ∃ b : E2 → End3,
      (∀ x ∈ V, D.tangent k (ψ x,l) = b x (D.angle k (ψ x,l))) ∧
      ∀ᵐ x ∂volume, x ∈ V → DifferentiableAt ℝ b x ∧ ‖b x‖ ≤ A ∧
        ‖fderiv ℝ b x‖ ≤ A / width D.δ D.e D.θ k := by
  obtain ⟨A,hA,H⟩ := tangent_table U.T U.Q ⟨L,hL⟩
  refine ⟨A,hA,?_⟩
  intro D r l hl k ψ V h
  obtain ⟨i,z,hi⟩ := h.obstacles k le_rfl
  let q := fun x => (D.pos k (ψ x,l)).1
  let v := fun x => (D.pos k (ψ x,l)).2
  let K := fun x => D.K k (ψ x,l)
  let a := D.T.radius i
  let o := D.T.ctr i z
  refine ⟨coefficient a⁻¹ ∘ incoming q v K o a U.Q.sf,?_,?_⟩
  · intro x hx
    have hc := h.retained x hx
    let j : Hit o a (q x,v x) := hit (hi x hx)
    have hr : 0 < a := D.T.radius_pos i
    have hn : D.T.nrm (D.contact k (ψ x,l)) = j.normal := nrm_eq (hi x hx).2.1
    have hk : obstacleK D.T (D.contact k (ψ x,l)) = a⁻¹ := obstacleK_eq (hi x hx).2.1
    have hf : D.P.sf = U.Q.sf := (congrArg (fun P : Params => P.sf) r.params).trans U.sf.symm
    have he : incoming q v K o a U.Q.sf x = Angular.ray U.Q j (K x) := by
      unfold incoming Angular.ray Hit.normal Hit.point
      rw [j.τ_eq_colTime hr (j.colDisc_pos hr (hi x hx).inner_normal_neg).2]
    rw [tangent,hn,hk,hf,Function.comp_apply,he]
    have hmem : Angular.ray U.Q j (K x) ∈ Angular.Reflection.domain U.Q :=
      r.ray hc.1 hl (subset_closure hc) (hi x hx)
    have hh := Angular.tangent_eq j hr (hi x hx).inner_normal_neg hmem (D.angle k (ψ x,l))
    rw [hh,show j.τ = D.T.tau1 (D.pos k (ψ x,l)) from rfl]
  have hb (x) (hx : x ∈ V) (y) (hy : y ∈ V) :
      ‖D.pos k (ψ x,l)-D.pos k (ψ y,l)‖ ≤ L*‖x-y‖ ∧ ‖K x-K y‖ ≤ L*‖x-y‖ := by
    simpa only [Nat.sub_self,pow_zero,one_mul] using h.variation k le_rfl x hx y hy
  rw [← r.table] at H
  have hm := H V q v K h.domain
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm,dist_eq_norm]
      exact (norm_fst_le (D.pos k (ψ x,l)-D.pos k (ψ y,l))).trans (hb x hx y hy).1)
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm,dist_eq_norm]
      exact (norm_snd_le (D.pos k (ψ x,l)-D.pos k (ψ y,l))).trans (hb x hx y hy).1)
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm,dist_eq_norm]; exact (hb x hx y hy).2)
  filter_upwards [hm] with x Hx
  intro hx
  have hc := h.retained x hx
  have he : (ψ x,l) ∈ D.live k := retained_mono (Nat.le_succ _) hc
  obtain ⟨hn,hp,_⟩ := cone_data (r.cone hc.1 hl (subset_closure he))
  obtain ⟨_,hd,ha,hb'⟩ := Hx hx i o (hit (hi x hx)) (hi x hx).inner_normal_neg
    (r.omega hc.1 hl k).1.2.1 (r.flight hc.1 hl k) hn hp
  exact ⟨hd,ha,hb'.trans (div_le_div_of_nonneg_left hA (r.width_range k).1
    (r.cosine hl hc (hi x hx)))⟩

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
