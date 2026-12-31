import Flows.Billiards3D.Landing.FrontReady
import Flows.Billiards3D.Fronts.FrontComplex
import Flows.Billiards3D.Fronts.FrontParameters
import Flows.Billiards3D.Landing.HeirPartitionResult

/-! # Single fronts under the disk rotation estimate -/

open Billiard3D MeasureTheory Set Filter Real Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Front
open Motion Rotation
variable {T : Table} {hT : T.FiniteHorizon} {P : Params} {h K : ℝ}

/-- An arbitrary prescribed curvature bound.
Enlarge the bound once before the collision steps. -/
theorem FrontClass.late (hp : FrontClass T P h) (hm : T.Mixing)
    (ht : ∀ L C : ℝ, 0 < L → 0 < C → DiskTilt hT P h L C) (K : ℝ) :
    ∃ C > 0, Late hT P K C := by
  obtain ⟨L,hL,hk,hb⟩ := invariant_bound T P K
  obtain ⟨A,B,hA,hB,hr⟩ := hp.reduction
  obtain ⟨C,hC,hc⟩ := hr.late_of_geometry hp.adm hA.le hB.le hL.le hb hT hm hp.advance
    hp.radius Partition.disk_partition (fun c => ht L c hL)
  refine ⟨C,hC,fun ℓ hs hl => hc ℓ hs ?_⟩
  intro u hu v hv
  exact (hl u hu v hv).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

/-- Uniform landing and decay from rotation.
One tower works for every admissible class. Its choice is independent
of the curvature bound, exponent of the observation and initial measure. -/
theorem fronts_of_rotation (hT : T.FiniteHorizon) (hm : T.Mixing) :
    ∃ (X Y ι : Type) (_ : MetricSpace X) (_ : MetricSpace Y)
      (_ : MeasurableSpace X) (_ : MeasurableSpace Y) (_ : MeasurableSpace ι)
      (S : YoungStructure (flow hT) X Y ι) (V : S.Realization),
      V.phaseMeasure = vol hT ∧ S.ExponentialTail ∧
      (∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/2 → Section.PlaqueEstimate S ξ) ∧
      ∀ (P : Params) (h : ℝ), FrontClass T P h →
      (∀ L C : ℝ, 0 < L → 0 < C → DiskTilt hT P h L C) →
      ∀ K : ℝ, ∃ E b ξ B c : ℝ, 0 < E ∧ 0 < b ∧ 0 < ξ ∧ ξ ≤ 1/2 ∧ 0 < B ∧ 0 < c ∧
        FrontLanding S P K E 1 P.γ b ξ ∧
        ∀ α : ℝ, 0 < α → α ≤ 1 →
          FrontRate hT P ℝ K α B (α*c/2) ∧ FrontRate hT P ℂ K α (4*B) (α*c/2) := by
  obtain ⟨X,Y,ι,m,n,i,j,k,S,V,hv,he,hs,hw⟩ := tower hT hm
  refine ⟨X,Y,ι,m,n,i,j,k,S,V,hv,he,hs,?_⟩
  intro P h hp ht K
  obtain ⟨C,hC,hl⟩ := hp.late hm ht K
  obtain ⟨E,b,ξ,A,c,hE,hb,hξ,hξ',hA,hc,hland,hg⟩ := hw P K C hC hl
  obtain ⟨B,hB,hr⟩ := hg.holder hA hc
  refine ⟨E,b,ξ,B,c,hE,hb,hξ,hξ',hB,hc,hland,?_⟩
  intro α ha hu
  have hreal : FrontRate hT P ℝ K α B (α*c/2) := by
    intro ℓ hℓ hK f N hf g L hg t ht
    rw [Real.norm_eq_abs]
    exact hr α ha hu ℓ hℓ hK f N hf g L hg t ht
  exact ⟨hreal,hreal.complex ha⟩

end Flows.Billiards3D.Front
