module

public import Flows.Framework.Criteria.SymbolicDomain

/-! # Branch data on the symbolic domain

The inverse branches on futures do not change. Consequently the
cylinder weights and the measure of the natural extension stay fixed.
The stable branches contract the symbolic metric by one half.
-/

@[expose] public section
open MeasureTheory Set Filter Function Topology
namespace Flows.Framework.YoungStructure.Realization
open Past
variable {ι X Y M : Type*} [MeasurableSpace ι] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι} (V : T.Realization)

/-- Symbolic branch data. Pull back the shift
and the unstable clock by the stable projection. -/
noncomputable def branches : BranchData X V.retained ι where
  inverse := T.B.inverse
  shift x a := T.B.shift x (V.project a)
  stable := V.push
  timeS := T.B.timeS
  timeU i a := T.B.timeU i (V.project a)

/-- Unchanged weights. Only the inverse future branch
and the one-step weights enter each product. -/
theorem weight_eq (w : List ι) (x : X) :
    weight V.branches T.q w x = weight T.B T.q w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => rw [weight,weight,ih]; rfl

/-- Unchanged measure on futures and sequences. The
same cylinder identities hold at each future after recoding. -/
theorem symbolic_base (G : NaturalExtension V.branches T.q T.F T.A T.ν T.ζ) :
    G.m = V.E.m := by
  let _ := T.countable
  let _ := T.symbols
  let _ := T.alphabet
  let _ : ProbabilityTheory.IsMarkovKernel G.K := ⟨fun x => ⟨G.normalized x⟩⟩
  let _ : ProbabilityTheory.IsMarkovKernel V.E.K := ⟨fun x => ⟨V.E.normalized x⟩⟩
  rw [G.disintegration,V.E.disintegration]
  apply Measure.compProd_congr
  refine Eventually.of_forall fun x => Past.measure_ext fun a n => ?_
  exact (G.cylinders x a n).trans
    ((congrArg ENNReal.ofReal (V.weight_eq _ _)).trans (V.E.cylinders x a n).symm)

/-- Strip law on symbolic pasts. Every strip and every
change of variables on the future space is unchanged. -/
theorem symbolic_strips : StripLaw V.branches T.q T.F T.A T.ν :=
  ⟨T.strips.sets,T.strips.cover,T.strips.disjoint,T.strips.inverse,T.strips.inside,
    T.strips.right,T.strips.left,T.strips.invariant,T.strips.positive,T.strips.measurable,
    T.strips.change⟩

variable [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace

/-- Symbolic contraction. The induced metric is the
first-difference metric on the retained pasts. -/
theorem push_contraction : StableContraction V.branches (1/2) where
  nonneg := by norm_num
  strict := by norm_num
  diameter a b := PiNat.dist_le_one a.val b.val
  contracts i a b := prepend_contract i a.val b.val

/-- Shift on the retained pasts. Remove the most
recent symbol. -/
def drop (a : V.retained) : V.retained := ⟨tail a.val,V.tail_mem a.property⟩

omit [TopologicalSpace ι] [DiscreteTopology ι] in
/-- Reading the head. Prepending the removed symbol
recovers the entire sequence. -/
theorem head_drop (a : V.retained) : a = V.push (a.val 0) (V.drop a) := by
  apply Subtype.ext
  funext j
  cases j <;> rfl

/-- Symbolic limit. At every retained sequence the
finite stable compositions converge to that sequence itself. -/
theorem symbolic_limit (a v : V.retained) :
    Tendsto (fun n => V.branches.prefix (pastWord a.val n) v) atTop (𝓝 a) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one V.push_contraction.nonneg V.push_contraction.strict)
    (fun _ => dist_nonneg) ?_
  intro n
  have he : a = V.branches.prefix (pastWord a.val n) (V.drop^[n] a) :=
    prefix_projection (B := V.branches) id Subtype.val V.drop (fun _ _ => rfl) V.head_drop n a
  have h := V.push_contraction.bound (pastWord a.val n) v (V.drop^[n] a)
  rw [← he] at h
  simpa [pastWord] using h

end Flows.Framework.YoungStructure.Realization
