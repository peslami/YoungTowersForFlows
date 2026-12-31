import Flows.Billiards3D.Tangencies.FluxGeometry
import Flows.Billiards3D.Exchange.Flux

/-! # Linear estimate for squared margin failure -/
open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {w : Orbit T} {s : ℝ}
local notation "X" => E3 × E3

open Table

/-- The line lies in the annulus and a witness lies on the actual flight. -/
theorem slab_of_failure (hT : T.FiniteHorizon) (w : Orbit T) (i : ℤ) {s : ℝ}
    (hs : s ≤ (offset T)^2) (h : ¬ Margins w i s) :
    ∃ b : Label T, |tanH (T.ctr b.1 b.2) (T.radius b.1) (w.col i)| < s ∧
      ∃ t ∈ Icc 0 (w.length i),
        ‖w.q i + t • w.v i - T.ctr b.1 b.2‖^2 - T.radius b.1 ^ 2 < s := by
  by_cases ha : s ≤ w.radius i ^ 2 * w.cosine i ^ 2
  · by_cases hb : s ≤ w.radius (i+1) ^ 2 * w.cosine (i+1) ^ 2
    · have hc : ¬ RefClear w i s := fun he => h ⟨ha,hb,he⟩
      unfold RefClear at hc
      push Not at hc
      obtain ⟨b,hb,hb',t,ht,he⟩ := hc
      obtain ⟨c,hc,hf⟩ := Motion.constants hT (offset_pos hT) (offset_separation hT)
      obtain ⟨_,_,hl,hr⟩ := signed_third w i hc (by rwa [hf]) b hb hb' ht he
      exact ⟨b,by rwa [abs_of_nonneg hl],t,ht,he⟩
    have hp := lt_of_not_ge hb
    refine ⟨w.ball (i+1),?_,w.length i,⟨(w.length_pos i).le,le_rfl⟩,?_⟩
    · change |tanH _ (w.radius (i+1)) _| < _
      rw [signed_finish,abs_neg,abs_of_nonneg (by positivity)]
      exact hp
    · rw [← w.flight]
      change ‖w.radial (i+1)‖^2 - w.radius (i+1)^2 < _
      rw [w.radial_norm,sub_self]
      exact lt_of_le_of_lt (by positivity) hp
  have hp := lt_of_not_ge ha
  refine ⟨w.ball i,?_,0,⟨le_rfl,(w.length_pos i).le⟩,?_⟩
  · change |tanH _ (w.radius i) _| < _
    rw [signed_start,abs_neg,abs_of_nonneg (by positivity)]
    exact hp
  · rw [zero_smul,add_zero]
    change ‖w.radial i‖^2 - w.radius i^2 < _
    rw [w.radial_norm,sub_self]
    exact lt_of_le_of_lt (by positivity) hp

/-- Cutoff.flux uses only a finite list of nearby lifts, normalized by
the full cell mass. The annulus width is s in squared transverse radius. -/
theorem single_flux (hT : T.FiniteHorizon) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s →
      (T.muFlat (offset T)) (flightBad T s) ≤ ENNReal.ofReal (C*s) := by
  obtain ⟨c,hc,hf⟩ := Motion.constants hT (offset_pos hT) (offset_separation hT)
  obtain ⟨C,hC,H⟩ := Cutoff.flux hc (A := 1) one_pos
  let δ := min 1 ((offset T)^2)
  have hδ : 0 < δ := lt_min one_pos (pow_pos (offset_pos hT) 2)
  refine ⟨max C δ⁻¹,hC.trans_le (le_max_left _ _),fun s hs => ?_⟩
  rcases le_total s δ with hu|hu
  · rw [← hf]
    refine (H s hs (flightBad T s) (flightBad_meas hT s) ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le))
    rintro _ _ ⟨w,rfl,hw⟩
    obtain ⟨b,hb,t,ht,he⟩ := slab_of_failure hT w 0 (hu.trans (min_le_right _ _)) hw
    have hlen := Cutoff.length_bounds w 0 hc hf
    have hv := w.v_unit 0
    have hq : ‖(flow0 t (w.col 0)).1 - (w.atSection 0).1‖ ≤ c.τmax := by
      rw [w.shifted hT,← hf]
      change ‖w.q 0 + t • w.v 0 - (w.q 0 + c.sf • w.v 0)‖ ≤ _
      rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_le]
      constructor <;> linarith only [ht.1,ht.2,hlen.1,hlen.2,c.sf_pos]
    have hh : ‖(flow0 t (w.col 0)).1 - T.ctr b.1 b.2‖ ≤ T.radius b.1 + 1 := by
      change ‖(flow0 t (w.col 0)).1 - T.ctr b.1 b.2‖^2 - _ < _ at he
      nlinarith only [he,hu.trans (min_le_left _ _),T.radius_pos b.1]
    refine ⟨b.1,b.2,?_,?_⟩
    · rw [norm_sub_rev] at hq
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hq hh).trans ?_)
      unfold Cutoff.R
      linarith only [hc.radius_le b.1]
    · rw [w.shifted hT,tanH_flow0 (show ‖(w.col 0).2‖ = 1 from hv),one_mul]
      exact hb.le
  · have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
    refine (measure_mono (subset_univ _)).trans ?_
    rw [measure_univ,← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (inv_mul_cancel₀ hδ.ne').symm.le.trans
      (mul_le_mul (le_max_right _ _) hu hδ.le (by positivity))

end Flows.Billiards3D.Section.Polygon
end
