module

public import ErgodicTheory.Entropy.Blocks
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # The entropy infimum and invariance under time reversal -/

@[expose] public section

open MeasureTheory MeasurableSpace Set
open Filter (atTop Tendsto Eventually)
open scoped ENNReal Topology
noncomputable section
namespace FlowEntropy
variable {X D E : Type*} {m n : MeasurableSpace X} [mX : MeasurableSpace X] [MeasurableSpace D] [MeasurableSpace E]
variable {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} {a : X → D} {b : X → E}
variable [Fintype D] [MeasurableSingletonClass D] [Fintype E] [MeasurableSingletonClass E]
variable {e : X ≃ᵐ X}

theorem rate_lower (hf : MeasurePreserving f μ μ) (he : MeasurableEmbedding f)
    (ha : Measurable a) (k : ℕ) :
    (k : ℝ) * rate μ f a ≤ H μ ⊥ (word f a k) := by
  rw [H_word hf he ha]
  have h : (∑ _i ∈ Finset.range k, rate μ f a) = (k : ℝ) * rate μ f a := by simp
  rw [← h]
  refine Finset.sum_le_sum fun i _ => H_antitone ?_ (future_le hf.measurable ha) ha
  exact (le_iSup (win f a) i).trans (wins f a).le

open Flows.ErgodicTheory

theorem partitionEntropy_eq_rate (hf : MeasurePreserving f μ μ) (he : MeasurableEmbedding f)
    (p : Partition X) : partitionEntropy f μ p = (rate μ f p.code : EReal) := by
  unfold partitionEntropy
  refine iInf_eq_of_forall_le_of_tendsto (F:=atTop) (fun i => EReal.coe_le_coe ?_) ?_
  · rw [← H_word_eq_refinedEntropy hf.measurable p,le_div_iff₀ (by positivity),mul_comm,
      ← Nat.cast_succ]
    exact rate_lower hf he p.measurable _
  · apply EReal.tendsto_coe.mpr
    have h := (rate_limit hf he p.measurable).comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,H_word_eq_refinedEntropy hf.measurable,
      div_eq_inv_mul] using h

end FlowEntropy
end

open MeasureTheory MeasurableSpace Set
open Filter (atTop Tendsto Eventually)
open scoped ENNReal Topology
noncomputable section
namespace FlowEntropy
variable {X D E : Type*} {m n : MeasurableSpace X} [mX : MeasurableSpace X] [MeasurableSpace D] [MeasurableSpace E]
variable {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} {a : X → D} {b : X → E}
variable [Fintype D] [MeasurableSingletonClass D] [Fintype E] [MeasurableSingletonClass E]
variable {e : X ≃ᵐ X}

omit [Fintype D] [MeasurableSingletonClass D] in
theorem reverse_alg (e : X ≃ᵐ X) (a : X → D) (k : ℕ) :
    alg (word e.symm a (k+1) ∘ e^[k]) = alg (word e a (k+1)) := by
  have hi : Function.LeftInverse (⇑e.symm) (⇑e) := e.symm_apply_apply
  rw [alg,← comap_comp]
  change (alg (word e.symm a (k+1))).comap (e^[k]) = _
  rw [alg_word,alg_word,comap_iSup,← Equiv.iSup_comp Fin.revPerm
    (g:=fun i : Fin (k+1) => alg (a ∘ e^[i.val]))]
  apply iSup_congr
  intro i
  have h : (⇑e.symm)^[i.val] ∘ (⇑e)^[k] = (⇑e)^[i.rev.val] := by
    ext x
    have hx := Function.iterate_add_apply (⇑e) i.val i.rev.val x
    rw [show i.val + i.rev.val = k by simp only [Fin.val_rev]; omega] at hx
    rw [Function.comp_apply,hx]
    exact hi.iterate i.val _
  rw [Fin.revPerm_apply, alg,comap_comp,Function.comp_assoc,h]

theorem H_reverse (hf : MeasurePreserving e μ μ) (ha : Measurable a) (k : ℕ) :
    H μ ⊥ (word e.symm a (k+1)) = H μ ⊥ (word e a (k+1)) := by
  have hi : MeasurableEmbedding ((⇑e)^[k]) := by
    induction k with
    | zero => exact MeasurableEmbedding.id
    | succ k ih => exact ih.comp e.measurableEmbedding
  have hw := word_meas e.symm.measurable ha (k+1)
  have h := H_pull (hf.iterate k) hi (m:=⊥) bot_le hw
  rw [comap_bot] at h
  exact h.symm.trans (H_same bot_le (hw.comp hi.measurable)
    (word_meas e.measurable ha _) (reverse_alg e a k))

theorem rate_inv (hf : MeasurePreserving e μ μ) (ha : Measurable a) :
    rate μ e.symm a = rate μ e a := by
  have h := (rate_limit (MeasurePreserving.symm e hf) e.symm.measurableEmbedding ha).comp
    (Filter.tendsto_add_atTop_nat 1)
  have h' := (rate_limit hf e.measurableEmbedding ha).comp (Filter.tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,H_reverse hf ha] at h h'
  exact tendsto_nhds_unique h h'

end FlowEntropy
end
