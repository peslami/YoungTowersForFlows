module

public import ErgodicTheory.Entropy.Past
public import ErgodicTheory.Entropy.Blocks

/-! # Adjoining generated partitions and zero-rate partitions -/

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

theorem rate_left (hf : MeasurePreserving f μ μ) (he : MeasurableEmbedding f)
    (ha : Measurable a) (hb : Measurable b) :
    rate μ f a ≤ rate μ f (fun x => (a x,b x)) :=
  rate_mono hf he ha (ha.prodMk hb) (by rw [alg_pair]; exact le_sup_left)

theorem rate_generated (he : MeasurePreserving e μ μ) (ha : Measurable a) (hb : Measurable b)
    (hg : alg b ≤ generated e a) :
    rate μ e (fun x => (a x,b x)) = rate μ e a :=
  le_antisymm (generated_bound he ha hb hg) (rate_left he e.measurableEmbedding ha hb)

theorem rate_zero_join (hf : MeasurePreserving f μ μ) (he : MeasurableEmbedding f)
    (ha : Measurable a) (hb : Measurable b) (hz : rate μ f b = 0) :
    rate μ f (fun x => (a x,b x)) = rate μ f a := by
  refine le_antisymm ((rate_sub hf.measurable ha hb).trans ?_) (rate_left hf he ha hb)
  rw [hz,zero_add]

/-- The entropy of b conditioned on the future of a is unchanged by adjoining
the present a-symbol when b has zero rate. -/
theorem H_present (he : MeasurePreserving e μ μ) (ha : Measurable a) (hb : Measurable b)
    (hz : rate μ e b = 0) :
    H μ (future e a) b = H μ (alg a ⊔ future e a) b := by
  have hu := future_le e.measurable ha
  have hv := future_le e.measurable hb
  have h := rate_zero_join he e.measurableEmbedding ha hb hz
  rw [rate_pair he.measurable ha hb,rate] at h
  have h₁ := H_antitone (μ:=μ) le_sup_right (sup_le hu hv) hb
  change _ ≤ rate μ e b at h₁
  have h₂ := H_antitone (μ:=μ) (sup_le_sup_right (le_sup_left : future e a ≤
    future e a ⊔ future e b) (alg b)) (sup_le (sup_le hu hv) hb.comap_le) ha
  have h₃ := H_antitone (μ:=μ) le_sup_left (sup_le hu hb.comap_le) ha
  have h₄ := H_balance (μ:=μ) hu ha hb
  rw [sup_comm (future e a) (alg a)] at h₄
  linarith

theorem saturation (he : MeasurePreserving e μ μ) (ha : Measurable a) (hb : Measurable b)
    (hz : rate μ e b = 0) (hg : alg b ≤ generated e a) : H μ (future e a) b = 0 := by
  have hp (k : ℕ) : H μ (future e (a ∘ e.symm^[k])) b = H μ (future e a) b := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ,← Function.comp_assoc,future_cancel,
        ← H_present he (ha.comp (e.symm.measurable.iterate k)) hb hz, ih]
  have ht := past_limit μ e ha hb
  simp_rw [hp,H_of_le (generated_le e ha) hb hg] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

end FlowEntropy
end

open MeasureTheory MeasurableSpace Set
noncomputable section
namespace FlowEntropy
variable {X D E : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X]
  [MeasurableSpace D] [MeasurableSpace E] {μ : Measure X} [IsProbabilityMeasure μ]
  {a : X → D} {b : X → E} [Fintype D] [MeasurableSingletonClass D]
  [Fintype E] [MeasurableSingletonClass E] {e : X ≃ᵐ X}

theorem H_of_representatives (hm : m ≤ mX) (hb : Measurable b)
    (hg : ∀ d, ∃ S : Set X, MeasurableSet[m] S ∧ S =ᵐ[μ] b ⁻¹' {d}) :
    H μ m b = 0 := by
  apply (H_zero_iff hm hb).mpr
  intro d
  obtain ⟨S,hs,he⟩ := hg d
  have hi : S.indicator (fun _ => (1:ℝ)) =ᵐ[μ] ind b d :=
    indicator_ae_eq_of_ae_eq_set he
  refine (condExp_congr_ae hi.symm).trans ?_
  rw [condExp_of_stronglyMeasurable hm (stronglyMeasurable_const.indicator hs)
    ((integrable_ind hb d).congr hi.symm)]
  exact hi

/-- It suffices to represent each cell separately in the bilateral name algebra.
No disjointness of the representatives on the exceptional set is required. -/
theorem rate_generated_ae (he : MeasurePreserving e μ μ) (ha : Measurable a) (hb : Measurable b)
    (hg : ∀ d, ∃ S : Set X, MeasurableSet[generated e a] S ∧ S =ᵐ[μ] b ⁻¹' {d}) :
    rate μ e (fun x => (a x,b x)) = rate μ e a := by
  refine le_antisymm ?_ (rate_left he e.measurableEmbedding ha hb)
  have h := (past_limit μ e ha hb).add_const (rate μ e a)
  rw [H_of_representatives (generated_le e ha) hb hg,zero_add] at h
  apply ge_of_tendsto h
  apply Filter.Eventually.of_forall
  intro i
  rw [← rate_back he ha hb i]
  refine (rate_bound e.measurable (ha.comp (e.symm.measurable.iterate i)) hb).trans
    (add_le_add le_rfl ?_)
  refine (rate_left he e.measurableEmbedding (ha.comp (e.symm.measurable.iterate i)) ha).trans ?_
  refine (rate_back he ha ha i).le.trans ?_
  exact rate_mono he e.measurableEmbedding (ha.prodMk ha) ha (by rw [alg_pair,sup_idem])

end FlowEntropy
end
