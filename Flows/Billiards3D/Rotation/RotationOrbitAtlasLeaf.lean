import Flows.Billiards3D.Transport.TransportAtlas
import Flows.Billiards3D.Rotation.RotationOrbitDescendantShift

/-! # Individual charts in the atlas of a tilted disk -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Angular.Jacobian Guard
variable {T : Table} {P : Params} {D : Disk} {ℓ m : StdPair}
    {O : E3 ≃ₗᵢ[ℝ] E3} {A B J K L M C t l d h H : ℝ} {k : ℕ}
    {ψ : E2 → E2} {c : E2 → ℝ}
local notation "q₀" => front D.F D.τ D.g D.z (l • D.a)
local notation "p₀" => velocity D.F D.g (l • D.a)
local notation "P₀" => patch O q₀ D.z d D.δ
local notation "Y₀" => backCoord O q₀ D.z d

/-- A chart for a fixed tilt and descendant.
The inverse position estimates use every intermediate positive
index. The current chart retains the full area derivative estimate. -/
theorem leaf_of_move (ha : D.T.Adm D.P) (hk : 0 < k)
    (a : Surface D.P q₀ p₀ D.z d L) (ho : O e3 = p₀ D.z) (hd : D.δ < d)
    (h₀ : D.T.IsPre D.P P₀) (hm : D.T.IsPair D.P m) (hb : Lip K m)
    (hψ : Distorted D.T D.P P₀ m t A ψ c)
    (hM : Move D.T D.P P₀ m k t (J*D.P.νs D.P.a^k)) (hJ : 0 ≤ J)
    (hs : ∀ y ∈ ball D.z D.δ, Clear D.T D.P (q₀ y,p₀ y) ∧
      |time D.τ D.z (l • D.a) y| ≤ D.P.sf)
    (hH : 0 < H) (hq : ∀ x ∈ ball D.z d, ‖fderiv ℝ q₀ x‖ ≤ H)
    (hq' : ∀ x ∈ ball D.z d, ∀ y ∈ ball D.z d,
      ‖fderiv ℝ q₀ x-fderiv ℝ q₀ y‖ ≤ H*‖x-y‖)
    (hw : ∀ σ ∈ Ioc (0:ℝ) 1, ∀ᵐ u ∂volume, u ∈ m.D → σ ≤ c u →
      0 < jac (Y₀ ∘ ψ) u ∧ DifferentiableAt ℝ (jac (Y₀ ∘ ψ)) u ∧
        ∀ v : E2, |fderiv ℝ (jac (Y₀ ∘ ψ)) u v / jac (Y₀ ∘ ψ) u| ≤ C/σ * ‖v‖) :
    D.Leaf l k K (2*J/L) C m (Y₀ ∘ ψ) := by
  have hmem : (P₀).D ⊆ coord O q₀ D.z '' ball D.z d := image_mono (ball_subset_ball hd.le)
  have hW := a.jacobian ho hH hq hq'
  let N := (L/2)⁻¹
  have hW' : Weight (P₀).D (jac Y₀) (H⁻¹^2) (2*N^2) (4*N*(N*(H*N*N))) :=
    ⟨fun _ hx => hW.lower _ (hmem hx),fun _ hx => hW.upper _ (hmem hx),
      fun _ hx _ hy => hW.lip _ (hmem hx) _ (hmem hy)⟩
  have hclock {u} (hu : u ∈ m.D) := branch_clock ha a ho hd h₀ hm hψ hM hk hs hu
  refine ⟨⟨hm,hb,plane_change a ho hd hm hψ (fun x hx =>
    (show 0 < H⁻¹^2 by positivity).trans_le (hW.lower x hx)),
    fun _ hu => jac_composite hm hψ h₀.std.isGen.graph.isOpen
      (fun _ hx => ((a.inverse ho).2.2 _ (hmem hx)).differentiableAt one_ne_zero) hW' hu,
    fun _ hu => (on_disk a ho hd (hψ.mem _ hu)).1,?_,
    ⟨t,fun _ hu => (hclock hu).1⟩,?_⟩,?_⟩
  · intro u hu v hv
    have hν := D.P.νs_pos D.P.a_pos
    exact (disk_contraction ha a ho hd h₀ hm hψ hM (by positivity) hu hv).trans_eq (by ring)
  · intro σ hσ
    filter_upwards [hw σ hσ] with u hu hu' hr
    exact (hu hu' (hr t (c u) (hclock hu').2.1 (hclock hu').2.2)).2
  intro i hi hin u hu v hv
  have hf {w} (hw : w ∈ m.D) : D.pos i ((Y₀ ∘ ψ) w,l) =
      (D.T.Fb D.P.sf)^[i] (D.T.xf D.P.sf (P₀).toStdGraph (ψ w)) := by
    simp only [Disk.pos,Disk.sectionMap,History.raw,state,show i ≠ 0 by omega,
      ↓reduceIte,sectionAt,Function.comp_apply,Table.xf,(on_disk a ho hd (hψ.mem _ hw)).2]
  rw [hf hu,hf hv]
  exact shifted_inverse ha h₀ hm hM hψ hi hin hu hv

end Flows.Billiards3D.Front.Rotation.Transport
