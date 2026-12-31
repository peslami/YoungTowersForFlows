module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! # Metric entropy of a measure-preserving selfmap

For an invariant measure of mass one the entropy of a finite partition
is the infimum of the mean refinement entropies over positive word lengths.
The supremum over partitions may be infinite. The formulas are defined
before imposing invariance so they also apply inside a variational principle.
-/

@[expose] public section
noncomputable section
namespace Flows.ErgodicTheory
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)

/-- Finite measurable partition.
The fibers of the label map are the cells. Empty cells are allowed. -/
structure Partition (X : Type*) [MeasurableSpace X] where
  k : ℕ
  code : X → Fin k
  measurable : Measurable code

/-- Refinement entropy.
Sum over all words, starting with the label at time zero. A cell of
zero mass contributes zero. -/
def refinedEntropy (p : Partition X) (n : ℕ) : ℝ :=
  ∑ w : (Fin n → Fin p.k),
    let m := μ.real {x | ∀ i : Fin n, p.code (f^[i.val] x) = w i}
    (-m) * Real.log m

/-- Entropy rate of a partition.
Each denominator is the number of symbols in the refinement. -/
def partitionEntropy (p : Partition X) : EReal :=
  ⨅ n : ℕ, ((refinedEntropy f μ p (n+1) / ((n:ℝ)+1) : ℝ) : EReal)

/-- Metric entropy.
Take the supremum over every finite measurable partition. -/
def metricEntropy : EReal :=
  ⨆ p : Partition X, partitionEntropy f μ p

variable {f μ}

/-- Measurable word cells. -/
theorem measurableSet_word (hf : Measurable f) (p : Partition X)
    {n : ℕ} (w : Fin n → Fin p.k) :
    MeasurableSet {x | ∀ i : Fin n, p.code (f^[i.val] x) = w i} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (p.measurable.comp (hf.iterate i.val)) (measurableSet_singleton (w i))

/-- Invariance of the mass of a word.
The same sequence of labels can start at any nonnegative time. -/
theorem word_mass (hf : MeasurePreserving f μ μ) (p : Partition X)
    {n : ℕ} (w : Fin n → Fin p.k) (m : ℕ) :
    μ {x | ∀ i : Fin n, p.code (f^[i.val + m] x) = w i} =
      μ {x | ∀ i : Fin n, p.code (f^[i.val] x) = w i} := by
  simpa only [preimage_ofPred_eq,Function.iterate_add_apply] using
    (hf.iterate m).measure_preimage (measurableSet_word hf.measurable p w).nullMeasurableSet

/-- Nonnegative refinement entropy.
The mass of every cell is at most one. -/
theorem refinedEntropy_nonneg (hμ : μ univ = 1) (f : X → X) (p : Partition X) (n : ℕ) :
    0 ≤ refinedEntropy f μ p n := by
  let : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have hm (s : Set X) : μ.real s ≤ 1 :=
    (measureReal_mono (subset_univ s)).trans_eq (by simp [measureReal_def,hμ])
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr measureReal_nonneg)
      (Real.log_nonpos measureReal_nonneg (hm _))

/-- Nonnegative metric entropy. -/
theorem metricEntropy_nonneg (hμ : μ univ = 1) (f : X → X) : 0 ≤ metricEntropy f μ := by
  let p : Partition X := ⟨1,fun _ => 0,measurable_const⟩
  refine le_trans ?_ (le_iSup (partitionEntropy f μ) p)
  exact le_iInf fun n => EReal.coe_nonneg.mpr
    (div_nonneg (refinedEntropy_nonneg hμ f p (n+1)) (by positivity))

end Flows.ErgodicTheory
