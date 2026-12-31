import Flows.Billiards3D.Landing.FrontProfiles

/-! # Landing on a billiard tower -/

open Billiard3D MeasureTheory Set Filter Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion FlightLayer
variable {T : Table} {h : T.FiniteHorizon} {d g : Phase T → ℝ} {δ α L : ℝ}

variable {P : Params} {ℓ : StdPair} {f : E3 × E3 → ℝ} {K N A c t : ℝ}

variable {X Y ι : Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {S : YoungStructure (flow h) X Y ι}
    {C a b ξ : ℝ}

/-- Approximate landing and flow tests.
The tower is chosen before the front parameters. Only qualitative
mixing of the collision map is required in the tower construction. -/
theorem tower (h : T.FiniteHorizon) (hm : T.Mixing) :
    ∃ (X Y ι : Type) (_ : MetricSpace X) (_ : MetricSpace Y)
      (_ : MeasurableSpace X) (_ : MeasurableSpace Y) (_ : MeasurableSpace ι)
      (S : YoungStructure (flow h) X Y ι) (V : S.Realization),
      V.phaseMeasure = vol h ∧ S.ExponentialTail ∧
      (∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/2 → Section.PlaqueEstimate S ξ) ∧
      ∀ (P : Params) (K C : ℝ), 0 < C → Late h P K C →
        ∃ E b ξ B c : ℝ, 0 < E ∧ 0 < b ∧ 0 < ξ ∧ ξ ≤ 1/2 ∧ 1 ≤ B ∧ 0 < c ∧
          FrontLanding S P K E 1 P.γ b ξ ∧ FrontTests h P K B c := by
  obtain ⟨X,Y,ι,m,n,i,j,k,S,V,hv,ht,hp⟩ := Section.single_plaques_of_mixing h hm
  refine ⟨X,Y,ι,m,n,i,j,k,S,V,hv,ht,hp,?_⟩
  have hz := S.distortion.exponent
  obtain ⟨U,b,J,_,hb,_,hu⟩ := V.unstable_representations ht
    (show 0 < S.ζ*1/2 by positivity) (by simp)
  obtain ⟨hx,hx',hr⟩ := V.density_bounds zero_lt_one le_rfl hu
  obtain ⟨F,hF⟩ := hr.invariant V hb
  rw [hv] at hF
  have he : S.ζ*1/2 ≤ 1/2 := hx'.trans (by linarith [S.exponent])
  obtain ⟨M,d,_,hd,hq,_⟩ := hp _ hx he
  intro P K C hC hw
  obtain ⟨E,hE,hl⟩ := hw.landing hC hF
  obtain ⟨B,c,hB,hc,hg⟩ := hl.tests hq hd hb hE one_pos P.γ_pos
  exact ⟨E,b,_,B,c,hE,hb,hx,he,hB,hc,hl,hg⟩
end Flows.Billiards3D.Front
