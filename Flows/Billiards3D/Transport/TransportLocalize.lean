import Flows.Billiards3D.Transport.EndLocalReadoutTangent
import Flows.Billiards3D.Rotation.RotationOrbitAtlasNeighborhood

/-! # Localizing the displacement estimates on the plane -/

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

/-- Regularity of the projected displacement at every retained point. -/
theorem Coordinates.projected_lip (w : D.Coordinates U l k ψ S ρ) (h : D.Ready U)
    (hl : l ∈ Ioo (0:ℝ) 1) (hr : LocallyLipschitzOn S ρ)
    (hx : x ∈ S) (hc : (ψ x,l) ∈ D.live (k+1)) :
    LocalLip (D.projected l k ψ ρ) x := by
  have hd : ContDiffAt ℝ 1 ψ x ∧ IsOpen S := by
    rcases w with ⟨-,rfl,rfl,-⟩ | ⟨m,hm,rfl,-⟩
    · exact ⟨contDiffAt_id,isOpen_ball⟩
    exact ⟨hm.change.smooth x hx,hm.change.domain⟩
  have hρ : LocalLip ρ x := by
    obtain ⟨C,S',hs,hC⟩ := hr hx
    rw [nhdsWithin_eq_nhds.mpr (hd.2.mem_nhds hx)] at hs
    exact ⟨S',hs,C,hC⟩
  have hg : LocalLip (fun x => (ψ x,l)) x := of_c1 (hd.1.prodMk contDiffAt_const)
  have ht := (h.tangent_lip hl hc).comp (f := fun x => (ψ x,l)) hg
  have hh : ContDiff ℝ 1 (fun z : (Map) × E3 => z.1 z.2) := contDiff_fst.clm_apply contDiff_snd
  exact (hρ.pair ht).post hh

/-- A common exceptional set for the retained chart cover.
Only a countable subfamily of the regular neighborhoods is needed. -/
theorem Coordinates.localize (w : D.Coordinates U l k ψ S ρ) {P : E2 → Prop}
    (h₀ : ∀ x, (x,l) ∈ D.live 1 →
        ∃ V, D.Block U L l 0 id V ∧ x ∈ V ∧ V ⊆ ball D.z D.δ)
    (hm : ∀ {k : ℕ} {m : StdPair} {ψ : E2 → E2}, D.Leaf l k U.K U.M U.C m ψ →
      ∀ᵐ x ∂volume, x ∈ m.D → (ψ x,l) ∈ D.live (k+1) →
        ∃ V, D.Block U L l k ψ V ∧ x ∈ V ∧ V ⊆ m.D)
    (H : ∀ V, D.Block U L l k ψ V → V ⊆ S → ∀ᵐ x ∂volume, x ∈ V → P x) :
    ∀ᵐ x ∂volume, x ∈ S → (ψ x,l) ∈ D.live (k+1) → P x := by
  let A := {x | ∃ V, D.Block U L l k ψ V ∧ x ∈ V ∧ V ⊆ S}
  have hA : ∀ᵐ x ∂volume, x ∈ S → (ψ x,l) ∈ D.live (k+1) → x ∈ A := by
    unfold A
    rcases w with ⟨rfl,rfl,rfl,-⟩ | ⟨m,h,rfl,-⟩
    · exact .of_forall fun x _ hx => h₀ x hx
    exact hm h
  choose! V hv hx hs using fun x (h : x ∈ A) => (show ∃ V, D.Block U L l k ψ V ∧
    x ∈ V ∧ V ⊆ S from h)
  have hi (x) (hx' : x ∈ A) : V x ∈ 𝓝[A] x :=
    mem_nhdsWithin_of_mem_nhds ((hv x hx').domain.mem_nhds (hx x hx'))
  obtain ⟨t,ht,hc,hu⟩ := TopologicalSpace.countable_cover_nhdsWithin hi
  have := hc.to_subtype
  filter_upwards [hA,ae_all_iff.mpr (fun y : t => H (V y) (hv y (ht y.property))
    (hs y (ht y.property)))] with x ha hb h₁ h₂
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hu (ha h₁ h₂))
  exact hb ⟨y,hy⟩ hxy

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
