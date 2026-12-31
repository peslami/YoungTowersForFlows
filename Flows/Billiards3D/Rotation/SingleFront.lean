import Flows.Billiards3D.Transport.TransportDisplacement
import Flows.Billiards3D.Transport.EndLocalSignedCharts
import Flows.Billiards3D.Transport.WeakDisk
import Flows.Billiards3D.Rotation.TiltResult
import Flows.Billiards3D.Fronts.FrontFamily

/-! # Equidistribution of single billiard wave fronts -/

open Billiard3D MeasureTheory Set Filter Real Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Front
open Motion Rotation Rotation.Transport
variable {T : Table} {P : Params} {h K C : ℝ}

/-- Proposition 22.7 (Rotation of a front in disk coordinates).
The signed correction estimates are uniform in the observation time. -/
theorem FrontClass.rotation (hp : FrontClass T P h) (hT : T.FiniteHorizon)
    (hK : 0 ≤ K) (hc : 0 ≤ C) : DiskTilt hT P h K C := by
  obtain ⟨_,_,_,_,_,_,hg⟩ := hp.growth
  exact tilt_of_signed hp hT hK hc fun _ hl =>
    signed_charts hp.adm hp.advance hl hg fun U =>
      Disk.signed_disks (Disk.chart_displacement U) hc

/-- Proposition 22.12 (Uniform landing of single fronts).
The Young structure is independent of the front class. The collision
map is assumed qualitatively mixing. -/
theorem single_front_landing (hT : T.FiniteHorizon) (hm : T.Mixing) :
    ∃ (X Y ι : Type) (_ : MetricSpace X) (_ : MetricSpace Y)
      (_ : MeasurableSpace X) (_ : MeasurableSpace Y) (_ : MeasurableSpace ι)
      (S : YoungStructure (flow hT) X Y ι) (V : S.Realization),
      V.phaseMeasure = vol hT ∧ S.ExponentialTail ∧
      (∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/2 → Section.PlaqueEstimate S ξ) ∧
      ∀ (P : Params) (h : ℝ), FrontClass T P h →
      ∀ K : ℝ, ∃ E b ξ B c : ℝ, 0 < E ∧ 0 < b ∧ 0 < ξ ∧ ξ ≤ 1/2 ∧ 0 < B ∧ 0 < c ∧
        FrontLanding S P K E 1 P.γ b ξ ∧
        ∀ α : ℝ, 0 < α → α ≤ 1 →
          FrontRate hT P ℝ K α B (α*c/2) ∧ FrontRate hT P ℂ K α (4*B) (α*c/2) := by
  obtain ⟨X,Y,ι,m,n,i,j,k,S,V,hv,he,hs,hw⟩ := fronts_of_rotation hT hm
  exact ⟨X,Y,ι,m,n,i,j,k,S,V,hv,he,hs,fun P h hp =>
    hw P h hp fun _ _ hL hC => hp.rotation hT hL.le hC.le⟩

/-- Conditional estimate for single wave fronts and heirs.
Assume qualitative mixing of the collision map. Every allowed density
exponent admits front classes. For each such class and each prescribed
curvature variation bound the constants work simultaneously for all
ready initial fronts and heirs, all times and both scalar fields. -/
theorem front_rates_of_collision_mixing (hT : T.FiniteHorizon) (hm : T.Mixing) :
    (∀ γ : ℝ, 0 < γ → γ < 1/2 → ∃ h : ℝ, ∃ P : Params, P.γ = γ ∧ FrontClass T P h) ∧
    ∀ (P : Params) (h : ℝ), FrontClass T P h → ∀ K : ℝ,
      ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ α : ℝ, 0 < α → α ≤ 1 →
        FrontRate hT P ℝ K α B (α*c/2) ∧ FrontRate hT P ℂ K α (4*B) (α*c/2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hw⟩ := single_front_landing hT hm
  refine ⟨fun _ hg hg' => front_parameters hT hg hg',?_⟩
  intro P h hp K
  obtain ⟨_,_,_,B,c,_,_,_,_,hb,hc,_,hr⟩ := hw P h hp K
  exact ⟨B,c,hb,hc,hr⟩

end Flows.Billiards3D.Front
