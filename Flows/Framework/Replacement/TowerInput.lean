module

public import Flows.Framework.Replacement.SignedUnfolding
public import Flows.Framework.Plaques.OriginPhase
public import Flows.Framework.Profiles.StablePairing

/-! # The normalized input on the tower -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Topology
open NaturalExtension
variable {v : X → ℝ → ℝ} {g : M → ℝ} {L : ℝ}

/-- Tower input. Multiply the sum over all
stable origins by the mean roof to cancel the normalization. -/
def towerInput (v : X → ℝ → ℝ) (z : (X × (ℕ → ι)) × ℝ) : ℝ :=
  (∫ x, T.B.timeS x ∂T.ν) * V.periodize (fun p => v p.1.1 p.2) z

include V in
/-- Positive normalizing factor.
The future marginal gives the same mean as the joint measure. -/
theorem input_mean_pos : 0 < ∫ x, T.B.timeS x ∂T.ν := by
  obtain ⟨h0,_,he⟩ := V.E.mean T.timeS T.integrable T.positive T.lower_ae
  rw [he] at h0
  exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h0)

/-- Measurable tower input.
The projected function ignores the symbolic past. -/
theorem measurable_towerInput (hm : Measurable (uncurry v)) :
    Measurable (V.towerInput v) :=
  measurable_const.mul (V.measurable_periodize
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

/-- Integrability of the input.
Use the marginal identity before summing over the origins. -/
theorem integrable_towerInput (hm : Measurable (uncurry v))
    (hi : Integrable (uncurry v) (T.ν.prod volume)) :
    Integrable (V.towerInput v) V.towerMeasure :=
  (V.integrable_periodize
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (V.stable_lift hi)).const_mul _

/-- For Lemma 7.5. Mass of the input.
The normalization cancels exactly for an integrable signed profile. -/
theorem towerInput_mass (hm : Measurable (uncurry v))
    (hi : Integrable (uncurry v) (T.ν.prod volume)) :
    (∫ z, V.towerInput v z ∂V.towerMeasure) = ∫ x, ∫ s, v x s ∂volume ∂T.ν := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  have hp : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have hf := hp.prod (MeasurePreserving.id (volume : Measure ℝ))
  have hk : Measurable (fun p : (X × (ℕ → ι)) × ℝ => v p.1.1 p.2) := hm.comp hf.measurable
  unfold towerInput
  rw [integral_const_mul,V.signed_unfolding hk (V.stable_lift hi),← mul_assoc,
    mul_inv_cancel₀ V.input_mean_pos.ne',one_mul]
  exact (integral_map hf.measurable.aemeasurable
    (hi.aestronglyMeasurable.mono_measure hf.map_eq.le)).symm.trans
      (by rw [hf.map_eq,integral_prod _ hi]; rfl)

/-- Observation of the input.
The projection gives the same point at every integer origin.
After unfolding, integrate in height at each fixed base point. -/
theorem towerInput_observe (hm : Measurable (uncurry v))
    (hi : Integrable (uncurry v) (T.ν.prod volume))
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ L) (t : ℝ) :
    (∫ z, V.towerInput v z * g (uncurry (orbit ψ T.b V.π) (V.D.flow.act t z))
      ∂V.towerMeasure) = V.stableObservation v t g := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  let k := fun z : (X × (ℕ → ι)) × ℝ =>
    v z.1.1 z.2 * g (ψ.act t (uncurry (orbit ψ T.b V.π) z))
  have hk : Measurable k :=
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hg.comp ((ψ.time t).comp (measurable_orbit ψ T.stable_origin V.measurable)))
  have he : k = stablePair T v (fun p => V.π p.2) t g := by
    funext z
    simp only [k,stablePair,uncurry,orbit,ψ.add]
  have hj : Integrable k (V.E.m.prod volume) := by
    rw [he]
    exact V.stable_pair_integrable hi (V.measurable.comp measurable_snd) t hg hb
  have hu : (fun z => V.towerInput v z * g (uncurry (orbit ψ T.b V.π) (V.D.flow.act t z)))
      =ᵐ[V.towerMeasure] fun z => (∫ x, T.B.timeS x ∂T.ν) * V.periodize k z := by
    filter_upwards [V.origin_phase,V.intertwines] with z hz ht
    simp only [towerInput,periodize,k,hz,ht,tsum_mul_right,mul_assoc]
  rw [integral_congr_ae hu,integral_const_mul,V.signed_unfolding hk hj,← mul_assoc,
    mul_inv_cancel₀ V.input_mean_pos.ne',one_mul,integral_prod _ hj,he]
  rfl

end
end Flows.Framework.YoungStructure.Realization
