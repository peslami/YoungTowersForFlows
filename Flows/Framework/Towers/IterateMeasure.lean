module

public import Flows.Framework.Towers.BlockProjection
public import Flows.Framework.Suspension.GroupedRectangle

/-! # The phase measure of an iterate

Changing the symbolic coordinates identifies the grouped tower
with the projection from the original pasts under the longer roof.
Each time section and the total mass acquire the same factor.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace ι] {ψ : BorelFlow M}
namespace YoungStructure.Realization
open NaturalExtension
variable {T : YoungStructure ψ X Y ι} (V : T.Realization)
    {k : ℕ} (hk : 0 < k) (W : (T.iterate hk).Realization)

/-- For Remark 2.4. Iterated phase measure. The two realizations
may use different strip selectors and different versions of the
coding map. Their projections to phase space coincide. -/
theorem iterate_phase : W.phaseMeasure = V.phaseMeasure := by
  let _ := T.countable
  let _ := T.symbols
  let _ := T.alphabet
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  have hm : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have ho := measurable_orbit ψ T.stable_origin V.measurable
  have ht : Measurable (T.B.timeS ∘ (Prod.fst : X × (ℕ → ι) → X)) :=
    T.timeS.comp measurable_fst
  have he := V.E.decoder_blocks W.E hk (π := V.π) (ρ := W.π) (y := T.start)
    (V.full.mono fun u h => V.limit u h _) (W.full.mono fun u h => W.limit u h _)
  have hf : ∀ᵐ p ∂V.E.m, (forward T.F V.E.label p).1 = T.F p.1 :=
    Eventually.of_forall fun _ => rfl
  have hr := elapsed_fst V.E.preserves hf T.B.timeS k
  have ha := projected_factor (V.E.blocks_joint W.E hk)
    (measurable_elapsed V.E.preserves.measurable ht k)
    ((T.iterate hk).timeS.comp measurable_fst) ho
    (measurable_orbit ψ T.stable_origin W.measurable)
    (hr.mono fun _ h => h.symm) (by
      filter_upwards [he] with p h
      funext t
      simp only [orbit,h])
  refine ha.trans (projected_iterate V.E.preserves ht
    (hm.quasiMeasurePreserving.ae (T.lower_ae.mono fun _ h => T.positive.le.trans h)) ho ?_ hk)
  filter_upwards [hm.quasiMeasurePreserving.ae V.E.strip,V.prepend_eq] with p hu hv
  intro s
  simp only [orbit,forward,comp_apply,hv,add_comm (T.B.timeS p.1) s,ψ.add,
    T.returnS (V.E.label p.1) p.1 hu]

end YoungStructure.Realization
end Flows.Framework
