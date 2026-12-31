module

public import Flows.Framework.Criteria.SymbolicBranches

/-! # Replacing geometric pasts by symbolic pasts

Use the larger of the old contraction factor and one half. The
elapsed-time stable estimate persists because the number of returns
has not changed. All other time estimates pull back directly.
-/

@[expose] public section
open MeasureTheory Set Filter Function Topology
namespace Flows.Framework.YoungStructure.Realization
open Past
variable {ι X Y M : Type*} [MeasurableSpace ι] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι} (V : T.Realization)

/-- Measurable stable branches. Each coordinate of
a prepended sequence is constant or an original coordinate. -/
theorem push_measurable (i : ι) : Measurable (V.push i) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro n
  cases n with
  | zero => exact measurable_const (a := i)
  | succ n => exact (measurable_pi_apply n).comp measurable_subtype_coe

/-- Elapsed-time estimates after recoding. The same
constants and exponent work with the enlarged contraction factor. -/
theorem symbolic_estimates :
    TimeEstimates ψ (fun p => T.b (p.1,V.project p.2)) (fun p => T.u (p.1,V.project p.2))
      T.partialMap (max T.lam (1/2)) T.ζ T.C where
  stable g hg x a b t ht :=
    (T.estimates.stable g hg x (V.project a) (V.project b) t ht).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T.distortion.factor.le (le_max_left _ _) _)
        T.distortion.constant)
  unstable g hg x x' a t ht := T.estimates.unstable g hg x x' (V.project a) t ht
  shift g hg x a s t ht := T.estimates.shift g hg x (V.project a) s t ht

/-- Distortion after recoding. Only the upper bound
for contraction of the future branches needs adjustment. -/
theorem symbolic_distortion : Distortion V.branches T.q (max T.lam (1/2)) T.ζ T.C where
  diameter := T.distortion.diameter
  positive := T.distortion.positive
  factor := T.distortion.factor.trans_le (le_max_left _ _)
  strict := max_lt T.distortion.strict (by norm_num)
  exponent := T.distortion.exponent
  constant := T.distortion.constant
  contracts i x y := (T.distortion.contracts i x y).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  logs := T.distortion.logs

variable [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace

/-- For Proposition 4.2. Symbolic Young structure. The two origins
use the limiting geometric past. Every symbolic stable branch acts
on the full retained domain. -/
noncomputable def recode : YoungStructure ψ X V.retained ι where
  phase_borel := T.phase_borel
  separable := T.separable
  future := T.future
  past := by
    let _ := T.countable
    let _ := T.symbols
    exact coordinate V.retained_borel V.retained_nonempty.some
  countable := T.countable
  symbols := T.symbols
  B := V.branches
  b p := T.b (p.1,V.project p.2)
  u p := T.u (p.1,V.project p.2)
  stable_origin := T.stable_origin.comp (measurable_fst.prodMk (V.project_measurable.comp measurable_snd))
  unstable_origin := T.unstable_origin.comp (measurable_fst.prodMk (V.project_measurable.comp measurable_snd))
  shift := T.shift.comp (measurable_fst.prodMk (V.project_measurable.comp measurable_snd))
  bounded := T.bounded.imp fun _ h x a => h x (V.project a)
  origin x a := T.origin x (V.project a)
  A := T.A
  F := T.F
  c := T.c
  positive := T.positive
  lower := T.lower
  lowerU i a := T.lowerU i (V.project a)
  timeS := T.timeS
  timeU i := (T.timeU i).comp V.project_measurable
  stable := V.push_measurable
  returnS i x hx a := by
    simpa only [branches,V.project_push] using T.returnS i x hx (V.project a)
  returnU i x hx a := by
    simpa only [branches,V.project_push] using T.returnU i x hx (V.project a)
  clock i x hx a := by
    simpa only [branches,V.project_push] using T.clock i x hx (V.project a)
  lam := max T.lam (1/2)
  ζ := T.ζ
  C := T.C
  exponent := T.exponent
  constant := T.constant
  contract i a b := (V.push_contraction.contracts i a b).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  regular x y a := T.regular x y (V.project a)
  estimates := V.symbolic_estimates
  ν := T.ν
  mass := T.mass
  support := T.support
  q := T.q
  strips := V.symbolic_strips
  distortion := V.symbolic_distortion
  integrable := T.integrable
  start := V.retained_nonempty.some
  coding G := by
    rw [V.symbolic_base G]
    exact V.retained_full.mono fun a ha => ⟨⟨a,ha⟩,V.symbolic_limit ⟨a,ha⟩ _⟩

/-- Same exponential tail. The roof and the future
measure are unchanged. -/
theorem recode_tail : V.recode.ExponentialTail ↔ T.ExponentialTail := Iff.rfl

end Flows.Framework.YoungStructure.Realization
