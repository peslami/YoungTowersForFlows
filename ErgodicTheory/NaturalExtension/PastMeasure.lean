module

public import ErgodicTheory.NaturalExtension.Words
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! # Existence of measures on pasts

We use the Ionescu–Tulcea construction with a fixed initial symbol, which
is dropped before measuring a cylinder. On a prefix of length n the next
measure is the weighted sum of point masses at the strip labels, evaluated
at the future obtained by applying those n inverse branches.
-/

@[expose] public section
open MeasureTheory Set PiNat Preorder ProbabilityTheory
open scoped ENNReal

namespace Flows.Framework.Past

variable {ι X Y : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  {B : BranchData X Y ι} {q : ι → X → ℝ}

/-- One-step measure. The mass of a strip label is
the corresponding branch weight. -/
noncomputable def stripMeasure (q : ι → X → ℝ) (x : X) : Measure ι :=
  Measure.sum fun i => ENNReal.ofReal (q i x) • Measure.dirac i

/-- Mass of a label. Countability permits evaluation of the
sum on the singleton. -/
theorem stripMeasure_singleton (x : X) (i : ι) :
    stripMeasure q x {i} = ENNReal.ofReal (q i x) := by
  classical
  rw [stripMeasure, Measure.sum_apply_of_countable]
  simp [Set.indicator, mul_ite]

omit [MeasurableSingletonClass ι] in
/-- One-step normalization. The branching identity is
used at every future. -/
theorem stripMeasure_mass (h : ∀ x, ∑' i, ENNReal.ofReal (q i x) = 1) (x : X) :
    stripMeasure q x univ = 1 := by
  rw [stripMeasure, Measure.sum_apply_of_countable]
  simpa using h x

/-- Prefix after the initial symbol. Index zero
of the auxiliary sequence is discarded. -/
def prefixList (n : ℕ) (u : ↥(Finset.Iic n) → ι) : List ι :=
  List.ofFn fun i : Fin n => u ⟨i.val+1,Finset.mem_Iic.mpr i.isLt⟩

/-- Successive strip measures. On the countable
space of finite prefixes each function into the space of measures is
measurable. -/
noncomputable def next (B : BranchData X Y ι) (q : ι → X → ℝ) (x : X) (n : ℕ) :
    Kernel (↥(Finset.Iic n) → ι) ι where
  toFun u := stripMeasure q (B.back (prefixList n u) x)
  measurable' := measurable_of_countable _

/-- Step along a cylinder. The next symbol has the
prescribed mass evaluated at the endpoint of the inverse word. -/
theorem next_cylinder (x : X) (n : ℕ) (u : ℕ → ι)
    (z : ↥(Finset.Iic n) → ι) (hz : prefixList n z = pastWord u n) :
    next B q x n z {u n} = ENNReal.ofReal (q (u n) (B.back (pastWord u n) x)) := by
  change stripMeasure q (B.back (prefixList n z) x) _ = _
  rw [hz, stripMeasure_singleton]

/-- Removing the initial symbol. This map also
acts as the shift on the original space of pasts. -/
def tail (u : ℕ → ι) (n : ℕ) := u (n+1)

omit [MeasurableSingletonClass ι] [Countable ι] in
/-- Measurable shift. Each coordinate is an evaluation. -/
theorem measurable_tail : Measurable (tail : (ℕ → ι) → ℕ → ι) :=
  Measurable.of_eval fun n => measurable_pi_apply (n+1)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] in
/-- Prefix fibers. Equality of the lists is exactly
agreement on the cylinder after the initial symbol. -/
theorem prefix_iff (n : ℕ) (u z : ℕ → ι) :
    prefixList n (frestrictLe n z) = pastWord u n ↔ tail z ∈ cylinder u n := by
  change pastWord (tail z) n = pastWord u n ↔ _
  constructor
  · intro h j hj
    have he := congrArg (fun w : List ι => w[j]?) h
    simpa [pastWord,List.getElem?_ofFn,hj] using he
  · exact word_eq

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] in
/-- Appending a symbol. This identifies the set on which
the successive product of measures is evaluated. -/
theorem prefix_succ (n : ℕ) (u : ℕ → ι) :
    (fun z : ℕ → ι => (frestrictLe n z,z (n+1))) ⁻¹'
      ({w | prefixList n w = pastWord u n} ×ˢ {u n}) =
      tail ⁻¹' cylinder u (n+1) := by
  ext z
  change (prefixList n (frestrictLe n z) = pastWord u n ∧ tail z n = u n) ↔ _
  rw [prefix_iff]
  change _ ↔ ∀ j, j < n+1 → tail z j = u j
  constructor
  · rintro ⟨h,e⟩ j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact h j hlt
    · exact e
  · exact fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj),h n (Nat.lt_succ_self _)⟩

end Flows.Framework.Past
