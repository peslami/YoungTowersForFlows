import Flows.Billiards3D.ExceptionalVolume.ChartSlice
import Flows.Billiards3D.FluxCharts.Lift
import Flows.Billiards3D.FluxCharts.ChartFluxBounds
import Flows.Billiards3D.FluxCharts.Rejections

/-! # Flux fraction of rejections captured by a single transverse sheet -/

open Billiard3D Real MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace ChartFlux

local notation "Z" => Plane × Plane

/-- The prefix depends only on the geometric and fraction constants.
The test and finite horizon of inspection are chosen after the prefix. -/
theorem volume_prefix {T : Table} (hT : T.FiniteHorizon) (i : Fin T.k)
    {e D c β α K ε : ℝ} (he : 0 < e) (hD : 0 < D) (hc : 0 < c) (hb : 0 < β)
    (ha : 0 < α) (hk : 0 < K) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (F G : Frame) (N : ℕ) (h : ℝ), 0 < h →
      ∀ (W : Set (Z)) (y : Z) (H : (Z) → ℝ) (d : Fin 2),
      MeasurableSet W → W ⊆ disk ×ˢ disk →
      (∀ u ∈ W, e ≤ ⟪cap G u.2,cap F u.1⟫) → c*h^4 ≤ volume.real W →
      W ⊆ ball y (D*h) →
      (∀ u ∈ ball y (3*(D*h)), DifferentiableAt ℝ H u ∧ β ≤ |fderiv ℝ H u (Pencil.axis d)|) →
      (∀ u ∈ W, ∀ w : Orbit T, w.col 0 = coordAt (T := T) (i,0) F G u →
        w.atSection 0 ∈ earlyBad T α (K*h) N → |H u| ≤ K*h*exp (-α*n₀)) →
      (T.muFlat (offset T)).real (box T i F G W ∩ earlyBad T α (K*h) N) <
        ε * (T.muFlat (offset T)).real (box T i F G W) := by
  have hL := low_pos hT i he
  have hU := high_pos hT i
  let C := high T i * Pencil.sliceConst * D^3 * K / β
  have ht : Tendsto (fun n : ℕ => C * exp (-α*n)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).const_mul C
  obtain ⟨n₀,hn⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε * low T i e * c by positivity))).exists
  refine ⟨n₀,?_⟩
  intro F G N h hh W y H d hW hDk he' hw hw' hd hsheet
  let s := K*h*exp (-α*n₀)
  have hR := mul_pos hD hh
  have hm : ContinuousOn H W := fun u hu => (hd u (ball_subset_ball
    (by linarith only [hR] : D*h ≤ 3*(D*h)) (hw' hu))).1.continuousAt.continuousWithinAt
  let E := (Subtype.val : W → (Z)) '' {u : W | |H u| ≤ s}
  have hE : MeasurableSet E := (MeasurableEmbedding.subtype_coe hW).measurableSet_image'
    (measurableSet_le (continuousOn_iff_continuous_domRestrict.mp hm).abs.measurable measurable_const)
  have hsub : E ⊆ W := by rintro _ ⟨u,_,rfl⟩; exact u.property
  have hs := Pencil.chart_slice d hR hb (show 0 ≤ s by unfold s; positivity) hE hd
    (by rintro _ ⟨u,hx,rfl⟩; exact ⟨hw' u.property,hx⟩)
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  have hμ : (T.muFlat (offset T)).real (box T i F G W ∩ earlyBad T α (K*h) N) ≤
      (T.muFlat (offset T)).real (box T i F G E) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [box_ae F G hT i W] with x hx h
    obtain ⟨u,hu,w,_,hwc,hx'⟩ := hx h.1
    have hu' : u ∈ E := ⟨⟨u,hu⟩,hsheet u hu w hwc (hx'.symm ▸ h.2),rfl⟩
    rw [← hx',w.shifted hT,hwc]
    exact mem_iUnion.mpr ⟨0,_,⟨_,⟨u,hu',rfl⟩,rfl⟩,by simp [tshift,lattice_zero]⟩
  have hE' := (box_bounds F G hT i hE (hsub.trans hDk) (fun u hu => he' u (hsub hu))).2
  have hW' := (box_bounds F G hT i hW hDk he').1
  refine lt_of_le_of_lt (hμ.trans (hE'.trans (mul_le_mul_of_nonneg_left hs hU.le))) ?_
  calc
    high T i * (Pencil.sliceConst * (D*h)^3 * (s/β)) =
        C * exp (-α*n₀) * h^4 := by unfold C s; ring
    _ < (ε * low T i e * c) * h^4 := mul_lt_mul_of_pos_right hn (pow_pos hh _)
    _ = ε * (low T i e * (c*h^4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hw hL.le).trans hW') hε.le

end ChartFlux

end Flows.Billiards3D.Section.Polygon
end
