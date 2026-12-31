module

public import Flows.Framework.Criteria.ContactIteration

/-! # Exponential mixing from distance boxes -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.Contact
noncomputable section
open Boxes
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {F : X → X} {ν : Measure X} {m : Measure Y}
    {d : X → X → Y → ℝ} {C c α β b r ρ : ℝ} {P : Set X × Set Y}
    {S : Set (Set X × Set Y)}


open Past
variable {K lam : ℝ} {k : ℕ}

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι}
    (V : T.Realization)

/-- The stable marginal of an iterate.
The grouped limit agrees almost everywhere with the
original decoder on the joint extension. -/
theorem stable (hk : 0 < k) (W : (T.iterate hk).Realization) :
    W.stableMeasure = V.stableMeasure := by
  let _ := T.countable
  let _ := T.symbols
  let _ := T.alphabet
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  have he := V.E.decoder_blocks W.E hk (π := V.π) (ρ := W.π) (y := T.start)
    (V.full.mono fun u h => V.limit u h _) (W.full.mono fun u h => W.limit u h _)
  have hp := V.E.blocks_past W.E hk
  unfold YoungStructure.Realization.stableMeasure
  rw [← hp.map_eq,Measure.map_map W.measurable hp.measurable,Measure.snd,
    Measure.map_map (W.measurable.comp hp.measurable) measurable_snd,
    Measure.map_map V.measurable measurable_snd]
  exact Measure.map_congr he

/-- Iterated displacement conditions.
The same boxes and gauge work for every sufficiently large
iterate and every realization of that iterate. -/
theorem iterate (h : Scales T.B.shift T.ν V.stableMeasure d C c α β)
    (hc : Contracts T.B d K lam) :
    ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k, ∀ W : (T.iterate hk).Realization,
      Conditions (T.iterate hk).B (T.iterate hk).F T.ν W.stableMeasure univ
        (Visits.fullFamily (T.iterate hk).F T.mass) (2*C) c 1 (1/2) β α := by
  let _ : IsFiniteMeasure V.stableMeasure := ⟨V.stable_mass.trans_lt ENNReal.one_lt_top⟩
  filter_upwards [h.blocks T.F T.mass T.shift hc] with k hk
  refine ⟨hk.1,fun W => ?_⟩
  rw [stable V hk.1 W]
  exact hk.2

/-- Mixing of the original tower.
Pass the correlation bounds through equality of the phase measures. -/
theorem mixing (h : Scales T.B.shift T.ν V.stableMeasure d C c α β)
    (hc : Contracts T.B d K lam) (ht : T.ExponentialTail)
    (a b : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ CorrelationRate ψ V.phaseMeasure ℝ a b P d ∧
      CorrelationRate ψ V.phaseMeasure ℂ a b (4*P) d := by
  obtain ⟨k,hk,he⟩ := (iterate V h hc).exists
  obtain ⟨W⟩ := (T.iterate hk).realize
  rw [← V.iterate_phase hk W]
  exact (W.main _ (he W) ((T.iterate_data hk).2.2.2.2.2.2 ht)).2.1 a b ha ha' hb hb'

/-- Clocks positive after grouping.
Start at any block satisfying the lower bounds and the
elapsed-time estimates. No one-step lower bound is used. -/
theorem grouped (D : BlockData ψ X Y ι) (hk : 0 < k) (L : D.Bounds k)
    (W : (D.group hk L).Realization)
    (h : Scales D.B.shift D.ν W.stableMeasure d C c α β) (hc : Contracts D.B d K lam)
    (ht : ∃ l : ℝ, 0 < l ∧ Integrable (fun x => Real.exp (l * D.B.timeS x)) D.ν)
    (a b : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ CorrelationRate ψ W.phaseMeasure ℝ a b P d ∧
      CorrelationRate ψ W.phaseMeasure ℂ a b (4*P) d := by
  apply mixing W h (hc.block D.F hk) _ a b ha ha' hb hb'
  obtain ⟨l,hl,hi⟩ := ht
  exact ⟨l / k, div_pos hl (by exact_mod_cast hk),
    Tower.elapsed_exponential D.strips.invariant D.timeS hl hi hk⟩

end
end Flows.Framework.Contact
