import Flows.Billiards3D.Mixing.ContactTower
import Flows.Billiards3D.Mixing.LayerTest
import Flows.Framework.Plaques.FixedPlaque

/-! # Fixed-time equidistribution on each unstable plaque -/

open Billiard3D Real MeasureTheory Set Filter Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {X Y ι : Type}
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {S : YoungStructure (flow hT) X Y ι}
    {d : X → X → Y → ℝ} {C c α β K θ ξ : ℝ}

/-- Estimates at a common thickened rate.
The rate is fixed before the past and the Hölder exponents of
the initial density and the phase test. -/
def PlaqueEstimate (S : YoungStructure (flow hT) X Y ι) (ξ : ℝ) : Prop :=
  ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ LipschitzPlaqueRate S (vol hT) ξ 2 A r ∧
    ∀ γ α : ℝ, ξ ≤ γ → 0 < α → α ≤ 1 → ∃ B : ℝ, 0 < B ∧
      ∀ (y : Y) (f : X → ℝ) (N : ℝ), HolderControl f γ N →
        ∀ (g : Phase T → ℝ) (L : ℝ), HolderControl g α L → ∀ t : ℝ, 0 ≤ t →
          |(∫ x, f x * g ((flow hT).act t (S.u (x,y))) ∂S.ν) -
            (∫ p, g p ∂vol hT) * (∫ x, f x ∂S.ν)| ≤
              B * exp (-α*r*t/(5/2+ξ)) * N * L

/-- Corollary 21.7 (Equidistribution on one unstable plaque).
Grouping the branches leaves both the unstable origin and the future
measure unchanged. The estimate holds on the entire past space. -/
theorem single_plaque (V : S.Realization) (hv : V.phaseMeasure = vol hT)
    (ht : S.ExponentialTail) (hs : Contact.Scales S.B.shift S.ν V.stableMeasure d C c α β)
    (hc : Contact.Contracts S.B d K θ) (hx : 0 < ξ) (hx' : ξ ≤ 1/2) :
    PlaqueEstimate S ξ := by
  obtain ⟨n,hn,he⟩ := (Contact.iterate V hs hc).exists
  obtain ⟨W⟩ := (S.iterate hn).realize
  obtain ⟨A,r,hA,hr,hp⟩ := W.plaque_decay _ (he W)
    ((S.iterate_data hn).2.2.2.2.2.2 ht) hx (by linarith only [hx']) (R:=2) (by norm_num)
  rw [V.iterate_phase hn W,hv] at hp
  have hp' : LipschitzPlaqueRate S (vol hT) ξ 2 A r := hp
  obtain ⟨B,hB⟩ := FlightLayer.fixed_layer hT
  exact ⟨A,r,hA,hr,hp',fun _ _ hγ ha ha' =>
    hp'.fixed_plaque (vol_unit hT) hB hA hr hx hx' hγ ha ha'⟩

/-- For Corollary 21.7. Simultaneous choice for all profile exponents.
The contact structure and the realization precede the choice of ξ. -/
theorem single_plaques_of_mixing (hT : T.FiniteHorizon) (hm : T.Mixing) :
    ∃ (X Y ι : Type) (_ : MetricSpace X) (_ : MetricSpace Y)
      (_ : MeasurableSpace X) (_ : MeasurableSpace Y) (_ : MeasurableSpace ι)
      (S : YoungStructure (flow hT) X Y ι) (V : S.Realization),
      V.phaseMeasure = vol hT ∧ S.ExponentialTail ∧
      ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/2 → PlaqueEstimate S ξ := by
  obtain ⟨C,lam,β,γ,K,κ,a₀,c₅,c,_,_,_,hγ,hK,_,_,_,_,
    n₀,_,z,_,W,hl,_,_,τ,l,u,hτ,_,hl',hu,h⟩ := tiled_towers hT hm
  obtain ⟨N,p,D,_,_,hD,_,_,G,h₁,h₂,_,_,_,_,_,_,hy,ht⟩ := (h 1).exists
  let := p.futureMetric hγ
  let := p.pastMetric hγ
  obtain ⟨ι,m,S,E,l',θ,hS,hc,hV⟩ := hy.contact h₁ hD h₂ hK ht hτ hl' hu
  obtain ⟨V⟩ := S.realize
  exact ⟨_,_,ι,_,_,_,_,m,S,V,(hV V).1,hS,
    fun _ => single_plaque V (hV V).1 hS (hV V).2.1 hc⟩

end Flows.Billiards3D.Section
