import Flows.Billiards3D.Rotation.RotationOrbitDescendantTime
import Flows.Billiards3D.Fronts.FrontExtend

/-! # Coverage of the original plane labels by the inverse charts -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Guard
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a u : E2} {r d L h : ℝ}
variable {ℓ m : StdPair} {s t K : ℝ} {n : ℕ} {x v : E2}
open Angular.Jacobian Motion

variable {G : Coll} {σ A : G.ι → ℝ} {ψ : G.ι → E2 → E2} {c : G.ι → E2 → ℝ}

/-- Coverage on the original front.
Pull back each cut by its own duration. The weights enter only
through the measure identity for the full collection. -/
theorem descendant_cover (ha : T.Adm P) (h : T.IsPre P ℓ) (hg : P.IsGenFamily G)
    (hs : Spread T ℓ G σ) (ht : ∀ i, 0 ≤ σ i)
    (hψ : ∀ i, Distorted T P ℓ (G.pair i) (σ i) (A i) (ψ i) (c i)) :
    ∀ᵐ x ∂volume.restrict ℓ.D, ∃ i, ∃ v ∈ (G.pair i).D, ψ i v = x := by
  let U := ⋃ i, (ℓ.phase ∘ ψ i) '' (G.pair i).D
  have hu : MeasurableSet U := by
    apply MeasurableSet.iUnion
    intro i
    apply (hg.pair i).graph.isOpen.measurableSet.image_of_continuousOn_injOn
    · refine h.std.isGen.graph.continuousOn_phase.comp ?_
        (fun v hv => subset_closure ((hψ i).mem v hv))
      exact fun v hv => ((hψ i).smooth v hv).continuousAt.continuousWithinAt
    · intro x hx v hv e
      apply (G.pair i).phase_injective
      rw [(hψ i).phase x hx,(hψ i).phase v hv]
      exact congrArg (T.flow (σ i)) e
  have he : ℓ.meas Uᶜ = 0 := by
    have hf : Measurable (Uᶜ.indicator (1 : E3 × E3 → ℝ≥0∞)) :=
      measurable_const.indicator hu.compl
    rw [← lintegral_indicator_one hu.compl,← hs _ hf,← total_timed T hg _ hf]
    unfold total
    apply tsum_eq_zero_iff.mpr
    intro i
    suffices hh : ∀ᵐ v ∂(G.pair i).chartMeas,
        Uᶜ.indicator (1 : E3 × E3 → ℝ≥0∞) (act T (-σ i) ((G.pair i).phase v)) = 0 by
      rw [lintegral_congr_ae hh,lintegral_zero,mul_zero]
    filter_upwards [(hg.pair i).ae_chartMeas] with v hv
    have hx := (hψ i).mem v hv
    rw [(hψ i).phase v hv,← positive T (ht i),Motion.add ha.const.finiteHorizon
      (h.mem_Omega ha hx),neg_add_cancel,positive T le_rfl,flow_zero]
    exact indicator_of_notMem (notMem_compl_iff.mpr
      (mem_iUnion.mpr ⟨i,v,hv,rfl⟩ : ℓ.phase (ψ i v) ∈ U)) _
  have hu' : ∀ᵐ y ∂ℓ.meas, y ∈ U := ae_iff.mpr he
  have hf := ae_of_ae_map h.std.toIsGenStdPair.aemeasurable_phase hu'
  have hρ := h.std.toIsGenStdPair.integrableOn_ρ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  filter_upwards [(ae_withDensity_iff' hρ).mp hf,ae_restrict_mem h.std.isGen.graph.isOpen.measurableSet]
    with x hx hx'
  obtain ⟨i,v,hv,e⟩ := mem_iUnion.mp (hx (ENNReal.ofReal_pos.mpr
    (h.std.toIsGenStdPair.ρ_pos x hx')).ne')
  exact ⟨i,v,hv,ℓ.phase_injective e⟩

/-- Coverage on the original disk.
The plane integral uses its exact area normalization. -/
theorem plane_cover {q p : E2 → E3} {O : E3 ≃ₗᵢ[ℝ] E3}
    (ha : T.Adm P) (a : Surface P q p z d L) (ho : O e3 = p z)
    (hr : 0 < r) (hd : r < d) (h : T.IsPre P (patch O q z d r))
    (hg : P.IsGenFamily G) (hs : Spread T (patch O q z d r) G σ) (ht : ∀ i, 0 ≤ σ i)
    (hψ : ∀ i, Distorted T P (patch O q z d r) (G.pair i) (σ i) (A i) (ψ i) (c i)) :
    ∀ᵐ y ∂volume.restrict (ball z r), ∃ i, ∃ v ∈ (G.pair i).D,
      backCoord O q z d (ψ i v) = y := by
  let Y := backCoord O q z d
  let W := patch O q z d r
  let U := ⋃ i, (Y ∘ ψ i) '' (G.pair i).D
  have hmem (i) (v) (hv : v ∈ (G.pair i).D) : ψ i v ∈ coord O q z '' ball z d :=
    image_mono (ball_subset_ball hd.le) ((hψ i).mem v hv)
  have hu : MeasurableSet U := by
    apply MeasurableSet.iUnion
    intro i
    apply (hg.pair i).graph.isOpen.measurableSet.image_of_continuousOn_injOn
    · exact fun v hv => (((a.inverse ho).2.2 _ (hmem i v hv)).continuousAt.comp
        ((hψ i).smooth v hv).continuousAt).continuousWithinAt
    · intro x hx v hv e
      have he : ψ i x = ψ i v := (back_mem (hmem i x hx)).2.symm.trans
        ((congrArg (coord O q z) e).trans (back_mem (hmem i v hv)).2)
      apply (G.pair i).phase_injective
      rw [(hψ i).phase x hx,(hψ i).phase v hv,he]
  have hn : (volume.restrict (ball z r)) Uᶜ = 0 := by
    have hv : 0 < volume.real (ball z r) := by rw [volume_real_ball z hr]; positivity
    have hz : (∫ x in W.D, W.ρ x * Uᶜ.indicator 1 (Y x)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [descendant_cover ha h hg hs ht hψ] with x hx
      obtain ⟨i,v,hv,rfl⟩ := hx
      have hm : Y (ψ i v) ∈ U := mem_iUnion.mpr ⟨i,v,hv,rfl⟩
      rw [indicator_of_notMem (notMem_compl_iff.mpr hm),mul_zero]; rfl
    rw [show (∫ x in W.D, W.ρ x * Uᶜ.indicator 1 (Y x)) = _ from
      a.normalized_plane ho hd (Uᶜ.indicator 1),integral_indicator_one hu.compl,
      div_eq_zero_iff] at hz
    exact (measureReal_eq_zero_iff (by rw [Measure.restrict_apply hu.compl]; exact measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)).mp (hz.resolve_right hv.ne')
  have hm : ∀ᵐ y ∂volume.restrict (ball z r), y ∈ U := ae_iff.mpr hn
  exact hm.mono fun _ hy => mem_iUnion.mp hy

end Flows.Billiards3D.Front.Rotation
