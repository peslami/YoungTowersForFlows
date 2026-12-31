module

public import ErgodicTheory.Entropy.Blocks

/-! # Finite partitions in the remote future have zero rate -/

@[expose] public section

open MeasureTheory MeasurableSpace Set
open Filter (atTop Tendsto)
open scoped Topology
noncomputable section
namespace FlowEntropy
variable {X D E : Type*} [mX : MeasurableSpace X] [MeasurableSpace D] [MeasurableSpace E]
variable {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} {a : X → D} {b : X → E}

/-- The algebra of coordinates at or after the given time. -/
abbrev later (f : X → X) (a : X → D) (k : ℕ) :=
  (alg a ⊔ future f a).comap (f^[k])

omit mX in
theorem later_succ (f : X → X) (a : X → D) (k : ℕ) :
    later f a (k+1) = (later f a k).comap f := by
  rw [later,later,comap_comp,Function.iterate_succ]

omit mX in
theorem later_union (f : X → X) (a : X → D) (k : ℕ) :
    later f a k ⊔ alg (word f a k) = alg a ⊔ future f a := by
  induction k with
  | zero => rw [later,Function.iterate_zero,comap_id,alg_word]; simp
  | succ k ih =>
    have h := congrArg (MeasurableSpace.comap f) ih
    rw [comap_sup,future_shift] at h
    rw [later_succ,alg_succ,sup_left_comm,win,h]

omit mX in
theorem later_antitone (f : X → X) (a : X → D) : Antitone (later f a) := by
  apply antitone_nat_of_succ_le
  intro k
  have h : (alg a ⊔ future f a).comap f ≤ alg a ⊔ future f a := by
    rw [future_shift]
    exact le_sup_right
  simpa only [later,comap_comp,Function.iterate_succ'] using
    (comap_mono (g := f^[k]) h)

omit mX in
theorem tail_block_le (ht : alg b ≤ ⨅ k : ℕ, later f a k) (k : ℕ) :
    alg (word f b k) ≤ later f a k := by
  rw [alg_word]
  refine iSup_le fun i => ?_
  have h := comap_mono (g := f^[i.val]) (ht.trans (iInf_le _ k))
  rw [alg,comap_comp,later,comap_comp,← Function.iterate_add] at h
  exact h.trans (later_antitone f a (Nat.le_add_right k i.val))

variable [Fintype D] [MeasurableSingletonClass D] [Fintype E] [MeasurableSingletonClass E]

omit [Fintype D] [MeasurableSingletonClass D] in
theorem later_le (hf : Measurable f) (ha : Measurable a) (k : ℕ) : later f a k ≤ mX :=
  (comap_mono (sup_le ha.comap_le (future_le hf ha))).trans (hf.iterate k).comap_le

theorem H_later (hf : MeasurePreserving f μ μ) (he : MeasurableEmbedding f)
    (ha : Measurable a) (k : ℕ) :
    H μ (later f a k) (word f a k) = k * rate μ f a := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    apply H_of_le (later_le hf.measurable ha _) (word_meas hf.measurable ha _)
    rw [alg_word]
    simp
  | succ k ih =>
    have hw := word_meas hf.measurable ha k
    have hp := hw.comp hf.measurable
    have hs : alg (word f a (k+1)) = alg (fun x => (a x,word f a k (f x))) := by
      rw [alg_succ,alg_pair,win,alg,alg,comap_comp]
      rfl
    have hm := later_le hf.measurable ha (k+1)
    have h := congrArg (MeasurableSpace.comap f) (later_union f a k)
    rw [comap_sup,future_shift,alg,comap_comp (f := word f a k)] at h
    rw [H_same hm (word_meas hf.measurable ha _) (ha.prodMk hp) hs,
      H_chain hm ha hp,later_succ,H_pull hf he (later_le hf.measurable ha k) hw,ih,
      h,Nat.cast_succ,add_mul,one_mul]
    rfl

theorem tail_block_lower (hf : MeasurePreserving f μ μ) (he : MeasurableEmbedding f)
    (ha : Measurable a) (hb : Measurable b)
    (ht : alg b ≤ ⨅ k : ℕ, later f a k) (k : ℕ) :
    H μ ⊥ (word f b k) + k * rate μ f a ≤ H μ ⊥ (word f (fun x => (a x,b x)) k) := by
  have hw := word_meas hf.measurable ha k
  have hv := word_meas hf.measurable hb k
  have hs := (word_pair f a b k).trans (alg_pair (word f a k) (word f b k)).symm
  rw [H_same bot_le (word_meas hf.measurable (ha.prodMk hb) k) (hw.prodMk hv) hs,
    H_chain bot_le hw hv,bot_sup_eq,← H_later hf he ha k]
  exact add_le_add le_rfl (H_antitone (tail_block_le ht k) (later_le hf.measurable ha k) hw)

theorem tail_rate_zero (hf : MeasurePreserving f μ μ) (he : MeasurableEmbedding f)
    (ha : Measurable a) (hb : Measurable b)
    (hpair : rate μ f (fun x => (a x,b x)) = rate μ f a)
    (ht : alg b ≤ ⨅ k : ℕ, (alg a ⊔ future f a).comap (f^[k])) : rate μ f b = 0 := by
  have h : rate μ f b + rate μ f a ≤ rate μ f (fun x => (a x,b x)) := by
    refine le_of_tendsto_of_tendsto ((rate_limit hf he hb).add tendsto_const_nhds)
      (rate_limit hf he (ha.prodMk hb)) ?_
    filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with k hk
    have hp := mul_le_mul_of_nonneg_left (tail_block_lower hf he ha hb ht k)
      (show 0 ≤ (k:ℝ)⁻¹ by positivity)
    rw [mul_add,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul] at hp
    exact hp
  exact le_antisymm (by linarith) (rate_nonneg hf.measurable hb)

end FlowEntropy
end
