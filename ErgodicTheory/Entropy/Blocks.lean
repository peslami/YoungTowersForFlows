module

public import ErgodicTheory.Entropy.Names
public import ErgodicTheory.MetricEntropy
public import ErgodicTheory.Entropy.JointRate

/-! # Finite word entropies and their normalized limit -/

@[expose] public section

open MeasureTheory Filter Real Set
noncomputable section
namespace FlowEntropy
variable {X D E : Type*} {m n : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
  {a : X → D} {b : X → E}
variable [IsProbabilityMeasure μ]
  [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
  [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]

open Flows.ErgodicTheory

theorem H_mass (ha : Measurable a) :
    H μ ⊥ a = ∑ d, negMulLog (μ.real (a ⁻¹' {d})) := by
  apply Finset.sum_congr rfl
  intro d _
  rw [condExp_bot,ind,integral_indicator (ha (measurableSet_singleton d)),
    setIntegral_const,integral_const]
  simp

theorem H_word_eq_refinedEntropy {f : X → X} (hf : Measurable f) (p : Partition X) (n : ℕ) :
    H μ ⊥ (word f p.code n) = refinedEntropy f μ p n := by
  rw [H_mass (word_meas hf p.measurable n)]
  apply Finset.sum_congr rfl
  intro w _
  have he : word f p.code n ⁻¹' {w} = {x | ∀ i : Fin n, p.code (f^[i.val] x) = w i} := by
    ext x
    exact funext_iff
  rw [he]
  rfl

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

theorem H_refinement (hm : m ≤ mX) (ha : Measurable a) (hb : Measurable b)
    (h : alg a ≤ alg b) : H μ m a ≤ H μ m b := by
  have hz : H μ (m ⊔ alg b) a = 0 := H_of_le (sup_le hm hb.comap_le) ha (h.trans le_sup_right)
  have h₀ : 0 ≤ H μ (m ⊔ alg a) b := H_nonneg (sup_le hm ha.comap_le) hb
  calc
    _ ≤ H μ m a + H μ (m ⊔ alg a) b := le_add_of_nonneg_right h₀
    _ = H μ m b := by rw [← H_balance hm ha hb,hz,add_zero]

theorem H_same (hm : m ≤ mX) (ha : Measurable a) (hb : Measurable b)
    (h : alg a = alg b) : H μ m a = H μ m b :=
  le_antisymm (H_refinement hm ha hb h.le) (H_refinement hm hb ha h.ge)

omit [Fintype D] [Fintype E] [MeasurableSingletonClass D] [MeasurableSingletonClass E] mX in
theorem alg_word_mono (f : X → X) (h : alg a ≤ alg b) (k : ℕ) :
    alg (word f a k) ≤ alg (word f b k) := by
  rw [alg_word,alg_word]
  apply iSup_mono
  intro i
  simpa only [alg,comap_comp] using (comap_mono (g:=f^[i.val]) h)

theorem H_succ (hf : MeasurePreserving f μ μ) (he : MeasurableEmbedding f)
    (ha : Measurable a) (k : ℕ) :
    H μ ⊥ (word f a (k+1)) = H μ ⊥ (word f a k) + H μ (win f a k) a := by
  have hw := word_meas hf.measurable ha k
  have hp := hw.comp hf.measurable
  have hs : alg (word f a (k+1)) = alg (fun x => (a x,word f a k (f x))) := by
    rw [alg_succ, alg_pair,win,alg,alg,comap_comp]
    rfl
  have h := H_pull hf he (m:=⊥) bot_le hw
  rw [MeasurableSpace.comap_bot] at h
  rw [H_same bot_le (word_meas hf.measurable ha _) (ha.prodMk hp) hs,
    H_chain bot_le ha hp,h,bot_sup_eq]
  rw [win,alg,comap_comp]

theorem H_word (hf : MeasurePreserving f μ μ) (he : MeasurableEmbedding f)
    (ha : Measurable a) (k : ℕ) :
    H μ ⊥ (word f a k) = ∑ i ∈ Finset.range k, H μ (win f a i) a := by
  induction k with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    apply H_of_le bot_le (word_meas hf.measurable ha _)
    rw [alg_word]
    simp
  | succ k ih => rw [H_succ hf he ha,ih,Finset.sum_range_succ]

theorem rate_limit (hf : MeasurePreserving f μ μ) (he : MeasurableEmbedding f)
    (ha : Measurable a) :
    Tendsto (fun k : ℕ => (k⁻¹ : ℝ) * H μ ⊥ (word f a k)) atTop (𝓝 (rate μ f a)) := by
  simp_rw [H_word hf he ha]
  exact mean_limit μ hf.measurable ha

theorem rate_mono (hf : MeasurePreserving f μ μ) (he : MeasurableEmbedding f)
    (ha : Measurable a) (hb : Measurable b) (h : alg a ≤ alg b) :
    rate μ f a ≤ rate μ f b := by
  refine le_of_tendsto_of_tendsto (rate_limit hf he ha) (rate_limit hf he hb)
    (Eventually.of_forall fun k => ?_)
  exact mul_le_mul_of_nonneg_left (H_refinement bot_le (word_meas hf.measurable ha k)
    (word_meas hf.measurable hb k) (alg_word_mono f h k)) (by positivity)

end FlowEntropy
end
