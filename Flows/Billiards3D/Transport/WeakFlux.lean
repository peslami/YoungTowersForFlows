import Flows.Billiards3D.Transport.WeakChange
import Flows.Billiards3D.Transport.WeakKernel
import Flows.Billiards3D.Transport.EndLocalLipChart
import Flows.Billiards3D.Transport.EndLocalLipResult
import Flows.Billiards3D.Transport.WeakSigned

/-! # Change of variables in the correction on an active chart -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard History
variable {D : Disk} {U : Bounds} {l : ℝ} {k : ℕ} {ψ W : E2 → E2} {S : Set E2}

/-- Local regularity of a scalar multiple. -/
theorem local_scale {f : E2 → ℝ} {x : E2} (hf : LocalLip f x) (hw : LocalLip W x) :
    LocalLip (fun y => f y • W y) x :=
  (hf.pair hw).post (show ContDiff ℝ 1 (fun z : ℝ × E2 => z.1 • z.2) from
    contDiff_fst.smul contDiff_snd)

/-- Divergence of the weighted displacement.
Restrict the chart to the open set on which all the required impacts
are retained before applying the change of variables. -/
theorem Ready.flux (r : D.Ready U) (hm : ContDiff ℝ 1 D.m)
    (hs : tsupport D.m ⊆ ball D.z D.δ) (hl : l ∈ Ioo (0:ℝ) 1)
    (hc : Change S ψ) (hj : ∀ x ∈ S, LocalLip (jac ψ) x)
    (hw : ∀ x ∈ S, (ψ x,l) ∈ D.live (k+1) → LocalLip W x ∧
      D.displacement k (ψ x,l) = fderiv ℝ ψ x (W x)) :
    ∀ᵐ x ∂volume, x ∈ S → (ψ x,l) ∈ D.live (k+1) →
      divergence (fun u => D.Y k (u,l)) (ψ x) * jac ψ x =
        divergence (fun u => jac ψ u • (D.weight (k+1) (ψ u,l) • W u)) x := by
  let V := {x ∈ S | (ψ x,l) ∈ D.live (k+1)}
  obtain ⟨ho,hf⟩ := r.active_chart hm hl hc (k+1)
  have hsub : V ⊆ S := fun _ h => h.1
  have hv : Change V ψ := ⟨ho,fun x hx => hc.smooth x hx.1,hc.injective.mono hsub,
    fun x hx => hc.regular x hx.1⟩
  have hy := (r.measurable hm hs k).2.2.2 l hl
  have hz : LocallyLipschitzOn V (fun u => jac ψ u • (D.weight (k+1) (ψ u,l) • W u)) := by
    intro x hx
    have ha : LocalLip (fun u => D.weight (k+1) (ψ u,l)) x := by
      obtain ⟨C,s,ht,hb⟩ := hf hx
      rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hx)] at ht
      exact ⟨s,ht,C,hb⟩
    obtain ⟨s,ht,C,hb⟩ := local_scale (hj _ hx.1) (local_scale ha (hw x hx.1 hx.2).1)
    exact ⟨C,s,mem_nhdsWithin_of_mem_nhds ht,hb⟩
  have he : ∀ x ∈ V, D.Y k (ψ x,l) =
      fderiv ℝ ψ x (D.weight (k+1) (ψ x,l) • W x) := by
    intro x hx
    rw [Y,ite_eq_left hl,(hw _ hx.1 hx.2).2,map_smul]
  filter_upwards [hv.divergence_eq hy.locallyLipschitzOn hz he] with x h hx ht
  exact h ⟨hx,ht⟩

end Flows.Billiards3D.Front.Rotation.Transport.Disk
