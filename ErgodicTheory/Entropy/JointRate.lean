module

public import ErgodicTheory.Entropy.Windows
public import ErgodicTheory.Entropy.ChainRule

/-! # Joint entropy and relative shifts of two labels

For a measure-preserving embedding, shifting just one label by one time step
preserves the joint rate. The two expansions of the chain rule give the identity. -/

@[expose] public section

open MeasureTheory MeasurableSpace Set
open Filter (Tendsto atTop)
open scoped ENNReal Topology
noncomputable section
namespace FlowEntropy
variable {X D E : Type*} {m n : MeasurableSpace X} [mX : MeasurableSpace X] [MeasurableSpace D] [MeasurableSpace E]
variable {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} {a : X → D} {b : X → E}
variable [Fintype D] [MeasurableSingletonClass D] [Fintype E] [MeasurableSingletonClass E]
variable {e : X ≃ᵐ X}

omit [Fintype D] [MeasurableSingletonClass D] mX in
theorem future_comp (a : X → D) (f : X → X) :
    future f (a ∘ f) = (future f a).comap f := by
  rw [future,future,comap_iSup]
  apply iSup_congr
  intro i
  rw [alg,alg,comap_comp,Function.comp_assoc,Function.comp_assoc,← Function.iterate_succ' f (i+1),← Function.iterate_succ f (i+1)]

omit [Fintype D] [MeasurableSingletonClass D] mX in
theorem extended (f : X → X) (a : X → D) :
    alg (a ∘ f) ⊔ future f (a ∘ f) = future f a := by
  rw [← future_shift f a,comap_sup,alg,comap_comp,future_comp]

theorem rate_comp (hf : MeasurePreserving f μ μ) (he : MeasurableEmbedding f) (ha : Measurable a) :
    rate μ f (a ∘ f) = rate μ f a := by
  rw [rate,rate,future_comp,H_pull hf he (future_le hf.measurable ha) ha]

theorem rate_nonneg (hf : Measurable f) (ha : Measurable a) : 0 ≤ rate μ f a :=
  H_nonneg (future_le hf ha) ha

omit [Fintype D] [MeasurableSingletonClass D] in
theorem future_cancel (e : X ≃ᵐ X) (a : X → D) :
    future e (a ∘ e.symm) = alg a ⊔ future e a := by
  have h := extended e (a ∘ e.symm)
  rw [Function.comp_assoc,show (⇑e.symm ∘ ⇑e) = id from funext e.symm_apply_apply,
    Function.comp_id] at h
  exact h.symm

omit [Fintype D] [MeasurableSingletonClass D] in
theorem future_back (e : X ≃ᵐ X) (a : X → D) (k : ℕ) :
    future e (a ∘ e.symm^[k]) = (future e a).comap (e.symm^[k]) := by
  unfold future
  rw [comap_iSup]
  apply iSup_congr
  intro i
  rw [alg,alg,comap_comp,Function.comp_assoc,Function.comp_assoc,
    (show Function.Commute (⇑e.symm) (⇑e) from fun x => by simp).iterate_iterate k (i+1) |>.comp_eq]

omit [Fintype D] [MeasurableSingletonClass D] in
theorem past_mono (e : X ≃ᵐ X) (a : X → D) :
    Monotone fun i => future e (a ∘ e.symm^[i]) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [Function.iterate_succ,← Function.comp_assoc,future_cancel]
  exact le_sup_right

end FlowEntropy
end

open MeasureTheory MeasurableSpace Set
open Filter (Tendsto atTop)
open scoped ENNReal Topology
noncomputable section
namespace FlowEntropy
variable {X D E : Type*} {m n : MeasurableSpace X} [mX : MeasurableSpace X] [MeasurableSpace D] [MeasurableSpace E]
variable {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} {a : X → D} {b : X → E}
variable [Fintype D] [MeasurableSingletonClass D] [Fintype E] [MeasurableSingletonClass E]
variable {e : X ≃ᵐ X}

theorem H_balance (hm : m ≤ mX) (ha : Measurable a) (hb : Measurable b) :
    H μ m b + H μ (m ⊔ alg b) a = H μ m a + H μ (m ⊔ alg a) b := by
  unfold alg
  rw [← H_chain hm ha hb, ← H_chain hm hb ha, H_swap]

theorem rate_pair (hf : Measurable f) (ha : Measurable a) (hb : Measurable b) :
    rate μ f (fun x => (a x,b x)) =
    H μ (future f a ⊔ future f b) b + H μ ((future f a ⊔ future f b) ⊔ alg b) a := by
  rw [rate,future_pair,H_chain (sup_le (future_le hf ha) (future_le hf hb)) ha hb]

omit [MeasurableSingletonClass D] [MeasurableSingletonClass E] in
theorem rate_swap (μ : Measure X) (f : X → X) (a : X → D) (b : X → E) :
    rate μ f (fun x => (a x,b x)) = rate μ f (fun x => (b x,a x)) := by
  rw [rate,rate,future_pair,future_pair,sup_comm,H_swap]

theorem rate_slide (hf : MeasurePreserving f μ μ) (he : MeasurableEmbedding f)
    (ha : Measurable a) (hb : Measurable b) :
    rate μ f (fun x => (a (f x),b x)) = rate μ f (fun x => (a x,b x)) := by
  have hu := future_le hf.measurable ha
  have hv := future_le hf.measurable hb
  change rate μ f (fun x => ((a ∘ f) x,b x)) = _
  rw [rate_swap,rate_pair hf.measurable hb (ha.comp hf.measurable),rate_pair hf.measurable ha hb,
    sup_assoc,sup_comm (future f (a ∘ f)),extended,sup_comm (future f b) (future f a),add_comm]
  congr 1
  rw [← H_pull hf he (sup_le (sup_le hu hv) hb.comap_le) ha, sup_comm (future f b), future_comp]
  rw [sup_assoc (future f a),sup_comm (future f b),comap_sup,future_shift]

end FlowEntropy
end
