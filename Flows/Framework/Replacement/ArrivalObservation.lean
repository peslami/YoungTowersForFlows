module

public import Flows.Framework.Replacement.DelayPairing
public import Flows.Framework.Replacement.ArrivalDecay

/-! # Observation of a translated tower input -/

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
variable {B γ D : ℝ}
variable {χ : ℝ → ℝ} {K : ℝ}
variable {A c R : ℝ} {U W : X × (ℕ → ι) → ℝ → ℝ}

/-- Observation before averaging.
The partition over integer origins leaves the phase unchanged.
Invariance moves the delay from the input to the phase test. -/
theorem arrival_observe (hk : Smoothing χ K) (hr : ∀ x y, |T.B.shift x y| ≤ R)
    (hs : ∀ x s, v x s ≠ 0 → |s| ≤ L) (hd : L+R+2 ≤ D)
    (hm : Measurable (uncurry v)) (hi : Integrable (uncurry v) (T.ν.prod volume))
    (ha : Integrable (uncurry (V.arrival χ v D)) (V.E.m.prod volume))
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ B) (t : ℝ) :
    (∫ z, V.arrival χ v D z.1 z.2 *
      g (ψ.act (t-D+z.2) (T.b (z.1.1,V.π z.1.2))) ∂V.E.m.prod volume) =
        V.stableObservation v t g := by
  let o := uncurry (orbit ψ T.b V.π)
  let F := fun z : (X × (ℕ → ι)) × ℝ =>
    V.arrival χ v D z.1 z.2 * g (ψ.act (t-D) (o z))
  let a := ∫ x, T.B.timeS x ∂T.ν
  have hu : Measurable (fun z => g (ψ.act (t-D) (o z))) :=
    hg.comp ((ψ.time _).comp (measurable_orbit ψ T.stable_origin V.measurable))
  have hf : Measurable F := (V.measurable_arrival hk hm D).mul hu
  have hj : Integrable F (V.E.m.prod volume) :=
    ha.mul_bdd hu.aestronglyMeasurable (ae_of_all _ fun _ => (Real.norm_eq_abs _).le.trans (hb _))
  have he : (fun z => a * V.periodize F z) =ᵐ[V.towerMeasure]
      fun z => V.towerInput v (V.D.flow.act (-D) z) * g (ψ.act (t-D) (o z)) := by
    filter_upwards [V.arrival_atOrigin hk hr hs hd,V.origin_phase,
      V.cutoff_partition hk.continuous.measurable hk.nonneg hk.mass] with z hz ho hp
    unfold periodize
    rw [← tsum_mul_left]
    refine Eq.trans (tsum_congr (g := fun i =>
      V.cutoff χ (V.D.atOrigin i z).1.2 (V.unstableHeight (V.D.atOrigin i z)) *
        (V.towerInput v (V.D.flow.act (-D) z) * g (ψ.act (t-D) (o z)))) ?_) ?_
    · intro i
      simp only [a,F,o,ho,← mul_assoc,hz i]
    rw [tsum_mul_right,hp.tsum_eq,one_mul]
  have ht := V.tower_preserves D
  have hd' := integral_map ht.measurable.aemeasurable
    (((V.integrable_periodize hf hj).const_mul a).aestronglyMeasurable.mono_measure ht.map_eq.le)
  rw [ht.map_eq] at hd'
  rw [← V.towerInput_observe hm hi hg hb t]
  calc
    _ = ∫ z, F z ∂V.E.m.prod volume := by simp only [F,o,uncurry,orbit,ψ.add]
    _ = ∫ z, a * V.periodize F z ∂V.towerMeasure := by
      rw [integral_const_mul,V.signed_unfolding hf hj,← mul_assoc]
      unfold a
      rw [mul_inv_cancel₀ V.input_mean_pos.ne',one_mul]
    _ = _ := by
      rw [hd']
      apply integral_congr_ae
      filter_upwards [ht.quasiMeasurePreserving.ae he,V.intertwines] with z hz ho
      rw [hz,← V.D.flow.add,neg_add_cancel,V.D.flow.zero]
      simp only [o,ho,← ψ.add,sub_add_cancel]

end
end Flows.Framework.YoungStructure.Realization
