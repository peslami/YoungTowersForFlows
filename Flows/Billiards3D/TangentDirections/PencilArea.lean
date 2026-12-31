import Flows.Billiards3D.TangentDirections.PencilNull

/-! # Exceptional tangent lines in spherical and auxiliary coordinates -/
open Billiard3D Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "X" => E3 × E3
variable {x v : X} {n p q y : E3} {r t l : ℝ}

open MeasureTheory Set Metric Curvature

set_option maxHeartbeats 700000 in
theorem ae_directions {P : (X) → Prop}
    (h : ∀ᵐ x ∂(volume : Measure E3).prod (volume : Measure E3), P (direct x.1,x.2)) :
    ∀ᵐ x ∂Billiard3D.area.prod (volume : Measure E3), P x := by
  let ν := (volume : Measure E3)
  let R := Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)
  have mp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hf := (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0:E3)).compl)
  have hi : MeasurableEmbedding (id : E3 → E3) := MeasurableEmbedding.id
  let μ := Measure.comap (Subtype.val : ({0}ᶜ : Set E3) → E3) ν
  have hμ : SigmaFinite μ := by
    apply SigmaFinite.of_map μ (f := (Subtype.val : ({0}ᶜ : Set E3) → E3)) hf.measurable.aemeasurable
    unfold μ
    rw [map_comap_subtype_coe (measurableSet_singleton (0:E3)).compl]
    infer_instance
  have hm : ∀ᵐ y ∂ν.prod (ν.toSphere.prod R), P ((y.2.1 : E3),y.1) := by
    rw [show ν.toSphere.prod R = _ from mp.map_eq.symm,
      ← Measure.map_id (μ := ν),Measure.map_prod_map _ _ measurable_id mp.measurable,
      (hi.prodMap (homeomorphUnitSphereProd E3).measurableEmbedding).ae_map_iff]
    have hs := (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
    have hu := ae_restrict_of_ae (s := (univ : Set E3) ×ˢ ({0}ᶜ : Set E3)) hs
    rw [← Measure.prod_restrict,Measure.restrict_univ,← map_comap_subtype_coe (measurableSet_singleton (0:E3)).compl] at hu
    have hmap := Measure.map_prod_map (volume : Measure E3)
      μ measurable_id hf.measurable
    rw [Measure.map_id] at hmap
    rw [hmap,(hi.prodMap hf).ae_map_iff] at hu
    simpa [direct] using hu
  have hs := (measurePreserving_prodAssoc ν ν.toSphere R).quasiMeasurePreserving.ae hm
  have he := MeasurableEmbedding.subtype_coe (isClosed_sphere (x := (0:E3)) (ε := 1)).measurableSet
  have hp := Measure.map_prod_map ν.toSphere ν he.measurable measurable_id
  rw [Measure.map_id] at hp
  rw [Billiard3D.area,hp,(he.prodMap hi).ae_map_iff]
  have nz (n : ℕ) : NeZero (Measure.volumeIoiPow n) := by
    constructor
    intro hz
    have ht := Measure.volumeIoiPow_apply_Iio n ⟨1,mem_Ioi.mpr one_pos⟩
    rw [hz,FunLike.coe_zero,Pi.zero_apply] at ht
    exact (ENNReal.ofReal_pos.mpr (by simp; positivity)).ne ht
  have hw := (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (Measure.ae_ae_of_ae_prod hs))
  filter_upwards [hw] with p hp
  obtain ⟨_,h'⟩ := hp.exists
  exact h'

theorem measurable_route (w : Walls) : Measurable (route w) := by
  induction w with
  | nil => exact measurable_id
  | cons a w ih =>
    apply ih.comp
    unfold advance colVel colNormal colPoint colTime colDisc
    fun_prop

def Avoid (a : E3) (ρ : ℝ) (w : Walls) (c : E3) (r : ℝ) (x : X) : Prop :=
  frame x ≠ 0 → ∀ l : ℝ, 0 < l → Regular l w (tangent a ρ x) →
    l ≤ -tanS c (route w (tangent a ρ x)) →
    tanH c r (route w (tangent a ρ x)) ≠ 0

theorem ae_avoid (a : E3) (ρ : ℝ) (w : Walls) (c : E3) (hr : 0 < r) :
    ∀ᵐ x ∂Billiard3D.area.prod (volume : Measure E3), Avoid a ρ w c r x := by
  have hm : Measurable (tangent a ρ) := by
    unfold tangent frame direct
    simp only [perpOp_apply]
    fun_prop
  have hf := regular_null ((volume : Measure E3).prod (volume : Measure E3))
    ((tanH c r ∘ route w) ∘ tangent a ρ)
    ((measurable_tanH.comp (measurable_route w)).comp hm)
  apply ae_directions
  have hz := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E3))
    (ν := (volume : Measure E3))).ae ((Set.countable_singleton (0:E3)).ae_notMem volume)
  filter_upwards [hf,hz] with ⟨p,v⟩ hv h0
  change p ≠ 0 at h0
  change Avoid a ρ w c r (direct p,v)
  have he : direct (direct p) = direct p := by
    exact (show ‖direct p‖⁻¹ • direct p = direct p by rw [direct_norm h0,inv_one,one_smul])
  have he' : frame (direct p,v) = frame (p,v) := by simp [frame,he]
  have he'' : tangent a ρ (direct p,v) = tangent a ρ (p,v) := by simp [tangent,he',he]
  unfold Avoid
  rw [he',he'']
  intro hne l hl h ht hg
  exact tangent_rank (x := (p,v)) h0 hne h hl ht hr hg (hv hg)

end Flows.Billiards3D.Section.Polygon.Pencil
end
