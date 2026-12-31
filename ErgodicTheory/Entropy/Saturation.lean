module

public import ErgodicTheory.Entropy.Generated
public import ErgodicTheory.Entropy.Shift
public import ErgodicTheory.Entropy.PartitionRate

/-! # Saturation along forward and backward names

For a binary partition of zero rate, take measurable representatives at all
future cutoffs before selecting endpoints. Intersect the resulting conull
sets for the two time directions to obtain a single conull set. -/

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

omit mX [Fintype D] [MeasurableSingletonClass D] in
theorem future_pow (f : X → X) (a : X → D) (k : ℕ) :
    future f (a ∘ f^[k]) = (future f a).comap (f^[k]) := by
  induction k with
  | zero => exact comap_id.symm
  | succ k ih =>
    rw [Function.iterate_succ,← Function.comp_assoc,future_comp,ih,comap_comp]

theorem remote_H (he : MeasurePreserving e μ μ) (ha : Measurable a) (hb : Measurable b)
    (hz : rate μ e b = 0) (hg : alg b ≤ generated e a) (k : ℕ) :
    H μ ((future e a).comap (e^[k])) b = 0 := by
  rw [← future_pow]
  induction k with
  | zero => exact saturation he ha hb hz hg
  | succ k ih =>
    rw [Function.iterate_succ,← Function.comp_assoc]
    rw [H_present he ((ha.comp (e.measurable.iterate k)).comp e.measurable) hb hz,extended]
    exact ih

/-- The two-valued label of an event, equal to one on the event. -/
def binary (A : Set X) := A.indicator (fun _ => (1 : Fin 2))

omit [IsProbabilityMeasure μ] in
theorem binary_meas {A : Set X} (h : MeasurableSet A) : Measurable (binary A) :=
  measurable_const.indicator h

omit mX in
theorem binary_one (A : Set X) (x : X) : binary A x = 1 ↔ x ∈ A := by
  classical
  simp [binary,indicator]

theorem one_direction (he : MeasurePreserving e μ μ) (ha : Measurable a) {A : Set X}
    (hb : MeasurableSet A) (hz : rate μ e (binary A) = 0) (hg : generated e a = mX) :
    ∃ S : Set X, MeasurableSet S ∧ (∀ᵐ x ∂μ, x ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, (∀ᶠ i : ℕ in atTop, a (e^[i] x) = a (e^[i] y)) → (x ∈ A ↔ y ∈ A) := by
  classical
  have hm (k : ℕ) : (future e a).comap (e^[k]) ≤ mX :=
    (comap_mono (future_le e.measurable ha)).trans (e.measurable.iterate k).comap_le
  have reps (k : ℕ) : ∃ U : Set X, MeasurableSet[(future e a).comap (e^[k])] U ∧ U =ᵐ[μ] A := by
    have h := (H_zero_iff (hm k) (binary_meas hb)).mp
      (remote_H he ha (binary_meas hb) hz (hg.symm ▸ (binary_meas hb).comap_le) k) 1
    refine ⟨μ[ind (binary A) 1 | (future e a).comap (e^[k])] ⁻¹' {(1:ℝ)},stronglyMeasurable_condExp.measurable (measurableSet_singleton (1:ℝ)),?_⟩
    filter_upwards [h] with x hx
    rw [mem_preimage, mem_singleton_iff,hx,ind_apply]
    simp [binary_one]
  choose U hu hv using reps
  have h : ∀ᵐ x ∂μ, ∀ k, x ∈ U k ↔ x ∈ A := ae_all_iff.mpr hv
  obtain ⟨S,hs,hsub,hfull⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨Sᶜ,hsub.compl,ae_iff.mpr (by simpa using hfull),?_⟩
  intro x hx y hy hxy
  have good : ∀ z ∈ Sᶜ, ∀ k, z ∈ U k ↔ z ∈ A := fun _ hz => Classical.byContradiction fun h' => hz (hs h')
  obtain ⟨k,hk⟩ := (eventual_events e a hxy).exists
  exact ((good x hx k).symm.trans (hk _ (hu k))).trans (good y hy k)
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

theorem bilateral (he : MeasurePreserving e μ μ) (ha : Measurable a) {A : Set X}
    (hb : MeasurableSet A) (hz : rate μ e (binary A) = 0)
    (hg : generated e a = mX) (hr : generated e.symm a = mX) :
    ∃ S : Set X, MeasurableSet S ∧ (∀ᵐ x ∂μ, x ∈ S) ∧ ∀ x ∈ S, ∀ y ∈ S,
      ((∀ᶠ i : ℕ in atTop, a (e^[i] x) = a (e^[i] y)) ∨
       (∀ᶠ i : ℕ in atTop, a (e.symm^[i] x) = a (e.symm^[i] y))) → (x ∈ A ↔ y ∈ A) := by
  obtain ⟨U,hu,hu',h⟩ := one_direction he ha hb hz hg
  obtain ⟨V,hv,hv',h'⟩ := one_direction (MeasurePreserving.symm e he) ha hb
    ((rate_inv he (binary_meas hb)).trans hz) hr
  refine ⟨U ∩ V,hu.inter hv,hu'.and hv',?_⟩
  intro x hx y hy hh
  exact hh.elim (h x hx.1 y hy.1) (h' x hx.2 y hy.2)

theorem translate_zero (he : MeasurePreserving e μ μ) {A : Set X}
    (hb : MeasurableSet A) (hz : rate μ e (binary A) = 0) (l : ℕ) :
    rate μ e (binary (e^[l] ⁻¹' A)) = 0 := by
  induction l with
  | zero => exact hz
  | succ i ih =>
    have heq : binary (e^[i+1] ⁻¹' A) = binary (e^[i] ⁻¹' A) ∘ e := by
      classical
      ext x
      simp [binary,indicator]
    rw [heq,rate_comp he e.measurableEmbedding (binary_meas ((e.measurable.iterate i) hb)),ih]

end FlowEntropy
end
