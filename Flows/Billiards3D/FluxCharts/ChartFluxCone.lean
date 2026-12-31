import Flows.Billiards3D.FluxCharts.ChartFlux
/-! # Slicing a spherical sector in axial coordinates -/
open Billiard3D Real MeasureTheory Set Metric
open scoped Topology ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace ChartFlux
variable (F G : Frame) {c : E3} {r : ℝ} {y : Plane}
open Curvature
variable {S : Set Plane} {t : ℝ}

/-- The spherical area is three times the enclosed cone volume. -/
theorem cone_area (hs : MeasurableSet S) :
    Billiard3D.area (cap F '' S) = 3 * volume (sector (cap F '' S)) := by
  have hm := (cap_emb F).measurableSet_image' hs
  rw [Billiard3D.area,Measure.map_apply measurable_subtype_coe hm,
    Measure.toSphere_apply' _ (measurable_subtype_coe hm)]
  have hu : ∀ x ∈ cap F '' S, ‖x‖ = 1 := by
    rintro _ ⟨y,_,rfl⟩
    exact cap_unit F y
  have h : Subtype.val '' ((Subtype.val : sphere (0:E3) 1 → E3) ⁻¹' (cap F '' S)) = cap F '' S := by
    ext x
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact hx,
      fun hx => ⟨⟨x,by simpa using hu x hx⟩,hx,rfl⟩⟩
  rw [h,show Module.finrank ℝ E3 = 3 by simp, Nat.cast_ofNat]
  congr 2
  ext x
  constructor
  · rintro ⟨s,hs',z,hz,rfl⟩
    have hn : ‖s • z‖ = s := by rw [norm_smul,hu z hz,mul_one,Real.norm_eq_abs,abs_of_pos hs'.1]
    refine ⟨by simpa [hn] using hs'.2,?_⟩
    change direct (s • z) ∈ cap F '' S
    rwa [direct,hn,inv_smul_smul₀ hs'.1.ne']
  intro hx
  exact ⟨‖x‖,⟨norm_pos_iff.mpr (sector_ne hu hx),by simpa using hx.1⟩,direct x,hx.2,norm_direct x⟩

def slice (F : Frame) (S : Set Plane) (t : ℝ) :=
  (fun x : Plane => F.axialMap (x,t)) ⁻¹' sector (cap F '' S)

/-- Every horizontal slice lies in a scaled copy of the plane set. -/
theorem slice_upper (hy : y ∈ slice F S t) : t ∈ Ioo (0:ℝ) 1 ∧ y ∈ t • S := by
  let z := F.axialMap (y,t)
  have hz : z ∈ sector (cap F '' S) := hy
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr (sector_ne
    (by rintro _ ⟨u,_,rfl⟩; exact cap_unit F u) hz)
  have hlt : ‖z‖ < 1 := by simpa using hz.1
  obtain ⟨u,hu,he⟩ := hz.2
  let r := ‖z‖ / ‖F.v + F.lift u‖
  have hd : 0 < ‖F.v + F.lift u‖ := zero_lt_one.trans_le (len F u)
  have eq : r • (u,(1:ℝ)) = (y,t) := by
    apply F.axialMap.injective
    rw [map_smul,coord]
    change r • _ = z
    rw [show r = ‖z‖ * ‖F.v + F.lift u‖⁻¹ by rw [← div_eq_mul_inv],mul_smul]
    change ‖z‖ • cap F u = z
    rw [he,norm_direct]
  have ht : r = t := by simpa using congrArg Prod.snd eq
  rw [← ht]
  exact ⟨⟨div_pos hp hd,(div_lt_iff₀ hd).mpr (by rw [one_mul]; exact hlt.trans_le (len F u))⟩,
    ⟨u,hu,congrArg Prod.fst eq⟩⟩

theorem slice_lower (hS : ∀ u ∈ S, ‖u‖ ≤ 1) (ht : t ∈ Ioo (0:ℝ) (1/2)) :
    t • S ⊆ slice F S t := by
  rintro _ ⟨u,hu,rfl⟩
  have ht' : 0 < t := ht.1
  have he : F.axialMap (t • u,t) = t • (F.v + F.lift u) := by
    rw [← coord,← map_smul]
    simp
  change F.axialMap (t • u,t) ∈ sector _
  rw [he]
  constructor
  · rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos ht']
    have hn := norm_add_le F.v (F.lift u)
    rw [F.unit,F.lift_norm] at hn
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hn.trans
      (add_le_add_right (hS u hu) 1)) ht'.le) (by linarith only [ht.2])
  refine ⟨u,hu,?_⟩
  change direct _ = direct (t • (F.v + F.lift u))
  rw [direct,direct,norm_smul,Real.norm_eq_abs,abs_of_pos ht',mul_inv_rev,mul_smul,
    inv_smul_smul₀ ht'.ne']

end ChartFlux

end Flows.Billiards3D.Section.Polygon
end
