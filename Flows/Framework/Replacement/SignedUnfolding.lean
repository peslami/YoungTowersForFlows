module

public import Flows.Framework.Replacement.RealizedUnfolding

/-! # Unfolding integrable signed functions -/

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
variable {k : (X × (ℕ → ι)) × ℝ → ℝ}

/-- Sum over origins. The mean roof factor
is kept separate from the sum. -/
def periodize (k : (X × (ℕ → ι)) × ℝ → ℝ) (z : (X × (ℕ → ι)) × ℝ) : ℝ :=
  ∑' i : ℤ, k (V.D.atOrigin i z)

/-- Measurability of the sum.
Each change of origin is measurable on the whole time axis. -/
theorem measurable_periodize (hk : Measurable k) : Measurable (V.periodize k) :=
  Measurable.tsum fun i => hk.comp (V.D.measurable_origin i)

/-- Absolute integral.
Apply nonnegative unfolding to the extended norm. -/
theorem origins_finite (hk : Measurable k) (hi : Integrable k (V.E.m.prod volume)) :
    (∫⁻ z, ∑' i : ℤ, ‖k (V.D.atOrigin i z)‖ₑ ∂V.towerMeasure) < ∞ := by
  obtain ⟨h0,_,hm⟩ := V.E.mean T.timeS T.integrable T.positive T.lower_ae
  rw [hm] at h0
  rw [V.unfolding hk.eNorm]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr h0)) hi.hasFiniteIntegral

/-- Absolute summability at almost every point.
The exceptional set is for the given integrable function. -/
theorem origins_summable (hk : Measurable k) (hi : Integrable k (V.E.m.prod volume)) :
    ∀ᵐ z ∂V.towerMeasure, Summable fun i : ℤ => k (V.D.atOrigin i z) := by
  have hm : Measurable (fun z => ∑' i : ℤ, ‖k (V.D.atOrigin i z)‖ₑ) :=
    Measurable.tsum fun i => hk.eNorm.comp (V.D.measurable_origin i)
  filter_upwards [ae_lt_top' hm.aemeasurable (V.origins_finite hk hi).ne] with z hz
  exact (tsum_eNorm_ne_top_iff_summable_norm.mp hz.ne).of_norm

/-- Integrability on the tower.
The sum of the norms dominates the norm of the sum. -/
theorem integrable_periodize (hk : Measurable k) (hi : Integrable k (V.E.m.prod volume)) :
    Integrable (V.periodize k) V.towerMeasure :=
  ⟨(V.measurable_periodize hk).aestronglyMeasurable,
    (lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm).trans_lt (V.origins_finite hk hi)⟩

/-- Nonnegative real tests.
Absolute summability allows passage to the extended reals. -/
theorem periodize_nonneg (hk : Measurable k) (hi : Integrable k (V.E.m.prod volume))
    (hp : ∀ p, 0 ≤ k p) :
    (∫ z, V.periodize k z ∂V.towerMeasure) =
      (∫ x, T.B.timeS x ∂T.ν)⁻¹ * ∫ p, k p ∂V.E.m.prod volume := by
  have he : (fun z => ENNReal.ofReal (V.periodize k z)) =ᵐ[V.towerMeasure]
      fun z => ∑' i : ℤ, ENNReal.ofReal (k (V.D.atOrigin i z)) := by
    filter_upwards [V.origins_summable hk hi] with z hz
    exact ENNReal.ofReal_tsum_of_nonneg (fun i => hp _) hz
  have hn : 0 ≤ᵐ[V.towerMeasure] V.periodize k := .of_forall fun _ => tsum_nonneg (fun i => hp _)
  have ht := integral_nonneg_of_ae (T.lower_ae.mono fun _ hx => T.positive.le.trans hx)
  rw [integral_eq_lintegral_of_nonneg_ae hn (V.measurable_periodize hk).aestronglyMeasurable,
    lintegral_congr_ae he,V.unfolding hk.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal ht,ENNReal.toReal_ofReal (integral_nonneg hp)]

/-- For Lemma 7.4. Signed unfolding.
Apply the nonnegative identity separately to the positive
and negative parts before subtracting the two integrals. -/
theorem signed_unfolding (hk : Measurable k) (hi : Integrable k (V.E.m.prod volume)) :
    (∫ z, V.periodize k z ∂V.towerMeasure) =
      (∫ x, T.B.timeS x ∂T.ν)⁻¹ * ∫ p, k p ∂V.E.m.prod volume := by
  let a := fun p => max (k p) 0
  let d := fun p => max (-k p) 0
  have ha : Measurable a := hk.max measurable_const
  have hd : Measurable d := hk.neg.max measurable_const
  have he (p) : a p - d p = k p := by
    unfold a d
    rcases le_total 0 (k p) with hl|hl
    · rw [max_eq_left hl,max_eq_right (neg_nonpos.mpr hl),sub_zero]
    · rw [max_eq_right hl,max_eq_left (neg_nonneg.mpr hl),zero_sub,neg_neg]
  have hm : V.periodize k =ᵐ[V.towerMeasure] fun z => V.periodize a z - V.periodize d z := by
    filter_upwards [V.origins_summable ha hi.pos_part,V.origins_summable hd hi.neg_part]
      with z hx hy
    simp only [periodize,← hx.tsum_sub hy,he]
  rw [integral_congr_ae hm,integral_sub (V.integrable_periodize ha hi.pos_part)
    (V.integrable_periodize hd hi.neg_part),
    V.periodize_nonneg ha hi.pos_part (fun _ => le_max_right _ _),
    V.periodize_nonneg hd hi.neg_part (fun _ => le_max_right _ _),← mul_sub,
    ← integral_sub hi.pos_part hi.neg_part]
  exact congrArg _ (integral_congr_ae (ae_of_all _ he))

end
end Flows.Framework.YoungStructure.Realization
