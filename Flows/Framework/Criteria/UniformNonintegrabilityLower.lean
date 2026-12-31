module

public import Flows.Framework.Criteria.UniformNonintegrabilityGap

/-! # The lower displacement estimate on symbolic pasts -/

@[expose] public section
open MeasureTheory Set Filter Function Topology
open scoped ENNReal
namespace Flows.Framework.IntervalBranches
noncomputable section
open Past
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {D : IntervalBranches ι} {u : X → ℝ}
    [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace

variable (V : T.Realization) (W : V.recode.Realization)

/-- Positive cylinder mass. Every finite prefix
has positive weight at each future. The symbolic projection agrees
with the identity on a set of full marginal measure. -/
theorem cylinder_positive (a : ℕ → ι) (n : ℕ) :
    0 < W.stableMeasure (Subtype.val ⁻¹' PiNat.cylinder a n) := by
  let _ := T.symbols
  let _ := T.countable
  obtain ⟨x⟩ := nonempty_of_measure_ne_zero (T.mass.trans_ne one_ne_zero)
  have hc : 0 < V.E.K x (PiNat.cylinder a n) := by
    rw [V.E.cylinders]
    exact ENNReal.ofReal_pos.mpr (weight_pos T.B T.q T.strips.positive _ _)
  have he : V.E.K x ≪ V.E.m.snd := by
    rw [V.E.conditional]
    exact withDensity_absolutelyContinuous _ _
  have hp : 0 < V.E.m.snd (PiNat.cylinder a n) :=
    pos_iff_ne_zero.mpr (fun h => hc.ne' (he h))
  rw [YoungStructure.Realization.stableMeasure,
    Measure.map_apply W.measurable (measurable_subtype_coe (measurable_cylinder a n)),
    V.symbolic_base W.E]
  refine hp.trans_le (measure_mono_ae ?_)
  have hw := W.full
  rw [V.symbolic_base W.E] at hw
  filter_upwards [V.retained_full,hw] with b hb hw'
  let v : V.retained := ⟨b,hb⟩
  have hh : W.π b = v := tendsto_nhds_unique (W.limit b hw' v) (V.symbolic_limit v v)
  intro h
  rw [mem_preimage,hh]
  exact h

namespace Presents
variable (h : D.Presents T u)
include h

/-- Lower estimate on a pair of pasts.
Use the initial future as center in both series. -/
theorem lower_pair (a b : V.retained) {δ : ℝ}
    (hg : ∀ t ∈ D.I, δ ≤ |D.gradient b.val t - D.gradient a.val t|) (x z : X) :
    δ*|u x-u z| ≤ |displacement V.recode.B.shift x z a b| := by
  have he := D.gap hg (h.inside x) (h.inside x) (h.inside z)
  simp only [← h.symbolic_shift V,sub_self,sub_zero] at he
  simpa only [displacement,sub_eq_add_neg,add_assoc,neg_add_rev,neg_neg,add_comm,add_left_comm]
    using he

/-- For Remark 4.4. Uniform lower bound for the product of two
stable marginals. The chosen cylinders and their product mass
do not depend on the futures. -/
theorem large {a b : ℕ → ι} {δ : ℝ} (hd : 0 < δ)
    (hg : ∀ t ∈ D.I, δ ≤ |D.gradient b t - D.gradient a t|) :
    ∃ c : ℝ, 0 < c ∧ ∀ x z, ENNReal.ofReal c ≤
      (W.stableMeasure.prod W.stableMeasure)
        {p | c*|u x-u z| ≤ |displacement V.recode.B.shift x z p.1 p.2|} := by
  let _ : IsFiniteMeasure W.stableMeasure := ⟨W.stable_mass.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨n,hn⟩ := D.cylinders hd hg
  let A : Set V.retained := Subtype.val ⁻¹' PiNat.cylinder a n
  let B : Set V.retained := Subtype.val ⁻¹' PiNat.cylinder b n
  let m := W.stableMeasure.prod W.stableMeasure
  have hp : 0 < m (A ×ˢ B) := by
    rw [show m = _ from rfl,Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (cylinder_positive V W a n).ne' (cylinder_positive V W b n).ne')
  let c := min (δ/2) (m (A ×ˢ B)).toReal
  refine ⟨c,lt_min (half_pos hd) (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)),fun x z => ?_⟩
  refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply measure_mono
  intro p hp'
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans
    (h.lower_pair V p.1 p.2 (hn _ hp'.1 _ hp'.2) x z)

end Presents
end
end Flows.Framework.IntervalBranches
