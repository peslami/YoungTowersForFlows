module

public import Flows.Framework.Criteria.UniformNonintegrabilityLower
public import Flows.Framework.Displacement.OneBoxConditions

/-! # Extension of displacement estimates along symbolic pasts -/

@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {ι X Y M : Type*} [MeasurableSpace ι] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι} (V : T.Realization)
variable [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace
variable (W : V.recode.Realization)

omit [TopologicalSpace ι] [DiscreteTopology ι] in
/-- Oscillation on a symbolic cylinder.
The future contraction bounds the change when only the tail varies. -/
theorem cylinder_displacement (x z : X) (a v : V.retained) (n : ℕ)
    (hv : v.val ∈ PiNat.cylinder a.val n) :
    |displacement T.B.shift x z (V.project v) (V.project a)| ≤
      2 * T.C * ((T.lam ^ (T.ζ / 2)) ^ n)^2 := by
  have he (b : V.retained) : V.project b =
      T.B.prefix (pastWord b.val n) (V.project (V.drop^[n] b)) :=
    prefix_projection (B := T.B) V.project Subtype.val V.drop (fun _ _ => rfl)
      (fun b => (congrArg V.project (V.head_drop b)).trans (V.project_push _ _)) n b
  have hw : pastWord v.val n = pastWord a.val n :=
    congrArg List.ofFn (funext fun j : Fin n => hv j j.isLt)
  rw [he v,he a,hw]
  simpa only [pastWord,List.length_ofFn] using T.strip_estimates.geometric
    (zero_le_one.trans T.constant) T.future.2.2.2 T.distortion.contracts (pastWord a.val n)
    x z (V.project (V.drop^[n] v)) (V.project (V.drop^[n] a))

include W in
/-- Removing the second exceptional past.
At a fixed anchor, choose one admissible past in each cylinder about
the target. The resulting displacement error tends to zero. -/
theorem all_second_pasts (x z : X) (y : Y) {R : ℝ≥0∞}
    (h : ∀ᵐ v ∂V.stableMeasure, magnitude T.B.shift x z y v ≤ R)
    (a : V.retained) : magnitude T.B.shift x z y (V.project a) ≤ R := by
  by_cases hr : R = ⊤
  · rw [hr]; exact le_top
  rw [← ENNReal.ofReal_toReal hr] at h ⊢
  refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mpr ?_
  rw [← V.recode_stable W] at h
  have hp := ae_of_ae_map V.project_measurable.aemeasurable h
  have hlam := Real.rpow_lt_one T.distortion.factor.le T.distortion.strict
    (half_pos T.distortion.exponent)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.rpow_pos_of_pos T.distortion.factor (T.ζ / 2)).le hlam
  have ht : Tendsto (fun n : ℕ => 2 * T.C * ((T.lam ^ (T.ζ / 2)) ^ n)^2 + R.toReal)
      atTop (𝓝 R.toReal) := by
    simpa using ((hlim.pow 2).const_mul (2*T.C)).add_const R.toReal
  refine ge_of_tendsto ht (.of_forall fun n => ?_)
  obtain ⟨v,hv,hval⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (IntervalBranches.cylinder_positive V W a.val n).ne' (ae_restrict_of_ae hp)
  have he := (displacement_anchor T.B.shift x z (V.project v) y (V.project a)).trans
    (add_le_add_left (V.cylinder_displacement x z a v n hv) _)
  refine he.trans (add_le_add le_rfl ?_)
  have hh := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hval
  rw [show displacement T.B.shift x z (V.project v) y =
    -displacement T.B.shift x z y (V.project v) by unfold displacement; ring,abs_neg]
  exact hh

end
end Flows.Framework.YoungStructure.Realization
