import Flows.Billiards3D.Mixing.ContactWord

/-! # Contact estimates for the billiard tower and decay for Liouville volume -/

open Billiard3D Real MeasureTheory Set Filter Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion Tiles
variable {T : Table} {hT : T.FiniteHorizon} {A : Block (periodic hT)}
    [MetricSpace A.I] [MetricSpace A.J] {γ K κ a β c D L : ℝ} {k : ℕ}

/-- Stable marginal of every realization.
The decoder and the present future recover the whole supported
rectangle law. Projection to the second factor gives the past measure. -/
theorem stable_of_rectangle [BorelSpace A.I] [SecondCountableTopology A.I]
    {H : A.I × A.J → ℝ} (h₁ : A.Q1 H L)
    {ι : Type} [MeasurableSpace ι]
    {Y : YoungStructure (flow hT) A.first.support A.J ι} (V : Y.Realization)
    (hv : MeasurePreserving (fun q => (q.1,V.π q.2)) V.E.m (A.retained H)) :
    V.stableMeasure = A.second := by
  have hh := (Branches.marginals h₁).2.comp hv
  rw [YoungStructure.Realization.stableMeasure,Measure.snd,
    Measure.map_map V.measurable measurable_snd]
  exact hh.map_eq

namespace Coded
variable {z : Orbit T} {b C lam : ℝ} {n₀ N : ℕ}
    {p : Coded (periodic hT) z b n₀ N C lam}

set_option maxHeartbeats 1200000 in
/-- For Theorem 21.5. Contact hypotheses on a billiard tower.
The normalized past measure is independent of the realization. -/
theorem Carries.contact {hγ : 0 < γ} {Q : p.block.I × p.block.J → ℝ}
    {U : Chart (periodic hT) K}
    (hy : p.Carries hγ Q k) (h₁ : p.block.Q1 Q L) (hL : 1 ≤ L)
    (h₂ : p.block.Q2 γ K) (hK : 1 ≤ K)
    (ht : p.block.Tiled U Q κ a β L c D) (hβ : Choice κ a β) (hc : 0 < c) (hD : 0 < D) :
    letI := p.futureMetric hγ
    letI := p.pastMetric hγ
    ∃ (ι : Type) (_ : MeasurableSpace ι)
      (Y : YoungStructure (flow hT) p.block.first.support p.block.J ι)
      (E l θ : ℝ), Y.ExponentialTail ∧ Contact.Contracts Y.B p.block.plaqueDist K θ ∧
      ∀ V : Y.Realization, V.phaseMeasure = vol hT ∧
        Contact.Scales Y.B.shift Y.ν V.stableMeasure p.block.plaqueDist E l
          (Choice.exponent a β) (β/4) ∧
        ∀ᶠ n : ℕ in atTop, ∃ hn : 0 < n, ∀ W : (Y.iterate hn).Realization,
          Boxes.Conditions (Y.iterate hn).B (Y.iterate hn).F Y.ν W.stableMeasure univ
            (Visits.fullFamily (Y.iterate hn).F Y.mass) (2*E) l 1 (1/2) (β/4) (Choice.exponent a β) := by
  let := p.futureMetric hγ
  let := p.pastMetric hγ
  have := p.future_borel hγ
  have := p.future_compact hγ
  have : IsFiniteMeasure (flat (periodic hT)) :=
    ⟨by rw [flat_one hT]; exact ENNReal.one_lt_top⟩
  obtain ⟨⟨u⟩,⟨v⟩,t,_,hy'⟩ := hy
  let : MeasurableSpace (p.Positive (periodicSteps hT) v) := ⊤
  obtain ⟨P,hP⟩ := hy' u v
  obtain ⟨m,⟨Y,hY,hB,_,_,_,_,hν,_,_,hV⟩,hm⟩ := (hP.and (eventually_gt_atTop 0)).exists
  obtain ⟨E,l,hs⟩ := ht.scales hβ hc hD h₁ hL h₂
  have hco : Contact.Contracts Y.B p.block.plaqueDist K ((exp (-γ))^m) := by
    rw [hB]
    exact (P.physical u.val v t h₂ hγ hK).block P.F hm
  refine ⟨_,_,Y,E,l,(exp (-γ))^m,hY,hco,fun V => ⟨(hV V).2,?_⟩⟩
  have hsc : Contact.Scales Y.B.shift Y.ν V.stableMeasure p.block.plaqueDist E l
      (Choice.exponent a β) (β/4) := by
    rw [stable_of_rectangle h₁ V (hV V).1,hν,hB]
    exact hs u.val v t
  exact ⟨hsc,Contact.iterate V hsc hco⟩

end Coded

set_option maxHeartbeats 1200000 in
/-- Conditional volume estimate for the billiard flow.
The qualitative mixing hypothesis concerns only the collision map.
The two Hölder exponents may be chosen independently. -/
theorem volume_mixing_of_collision_mixing (hT : T.FiniteHorizon) (hm : T.Mixing)
    (a b : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ CorrelationRate (flow hT) (vol hT) ℝ a b P d ∧
      CorrelationRate (flow hT) (vol hT) ℂ a b (4*P) d := by
  obtain ⟨C,lam,β,γ,K,κ,a₀,c₅,c,_,_,_,hγ,hK,_,_,_,_,
    n₀,_,z,_,W,hl,_,_,τ,l,u,hτ,_,hl',hu,h⟩ := tiled_towers hT hm
  obtain ⟨N,p,D,_,_,hD,_,_,G,h₁,h₂,_,_,_,_,_,_,hy,ht⟩ := (h 1).exists
  let := p.futureMetric hγ
  let := p.pastMetric hγ
  obtain ⟨ι,m,Y,E,l',θ,hY,hc,hV⟩ := hy.contact h₁ hD h₂ hK ht hτ hl' hu
  obtain ⟨V⟩ := Y.realize
  rw [← (hV V).1]
  exact Contact.mixing V (hV V).2.1 hc hY a b ha ha' hb hb'

end Flows.Billiards3D.Section
