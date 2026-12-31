import Flows.Billiards3D.Flow.MotionInvariant
import Flows.Billiards3D.Flow.VolumeDisintegration
import Flows.Billiards3D.Flow.BorelAction

/-! # Invariant normalized volume and the boundary convention -/

open Billiard3D MeasureTheory Set
noncomputable section
namespace Flows.Billiards3D
variable {T : Table}

namespace Volume

/-- Interior concentration in the free cell.
The velocity factor is supported on the unit sphere. -/
theorem ae_free (T : Table) :
    ∀ᵐ x ∂flowVolume T, x ∈ free T ∧ x ∈ Motion.physical T := by
  unfold flowVolume
  rw [Measure.prod_smul_right,Measure.prod_smul_left]
  apply Measure.ae_smul_measure
  apply Measure.ae_smul_measure
  have he : cube ∩ free T = freeCell T ×ˢ (univ : Set E3) := by
    ext x
    simp [cube,free,freeCell]
  have hm := cube_meas.inter (free_meas T)
  rw [he] at hm
  have hx : ∀ᵐ x ∂((volume : Measure E3).prod area).restrict
      (freeCell T ×ˢ (univ : Set E3)), x ∈ freeCell T ×ˢ (univ : Set E3) :=
    ae_restrict_mem hm
  rw [← Measure.prod_restrict,Measure.restrict_univ] at hx
  filter_upwards [hx,Measure.quasiMeasurePreserving_snd.ae ae_area] with x h h'
  refine ⟨h.1.2,fun hi => h.1.2 (interior_subset hi),?_⟩
  rwa [Metric.mem_sphere,dist_zero_right]

end Volume

namespace Motion
open Volume
variable (hT : T.FiniteHorizon)

/-- Boundary nullity after projection.
A lattice translation of a free point remains free. -/
theorem ae_free : ∀ᵐ p ∂vol hT, lift p ∈ free T := by
  refine (ae_map_iff (project_meas hT).aemeasurable
    ((free_meas T).preimage (lift_meas T))).mpr ?_
  filter_upwards [Volume.ae_free T] with x hx
  rw [lift,project_val hT hx.2,rep_proj]
  obtain ⟨v,hv⟩ := reduce_shift x
  rw [hv]
  intro h
  apply hx.1
  have hu := T.scatterers_add_lattice h (-v)
  simpa only [tshift,add_assoc,← lattice_add,add_neg_cancel,lattice_zero,add_zero] using hu

/-- Volume invariance for every real time.
The Borel action agrees with the billiard evolution on the full outgoing domain. -/
theorem flow_preserves (t : ℝ) :
    MeasurePreserving ((flow hT).act t) (vol hT) (vol hT) := by
  refine ⟨(flow hT).time t,?_⟩
  exact (Measure.map_congr ((vol_full hT).mono fun _ hp => flow_eq hT t hp)).trans
    (preserves hT t).map_eq

end Motion

end Flows.Billiards3D
