module

public import ErgodicTheory.Entropy.Saturation
public import ErgodicTheory.Entropy.RemoteFuture

/-! # From Pinsker triviality to the Kolmogorov property

A countable lower limit yields one version of a set that belongs modulo
null sets to every future algebra. The remote-future rate bound then permits
application of the zero-rate hypothesis. -/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped Topology ENNReal
noncomputable section
namespace FlowEntropy
variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
variable {e : X ≃ᵐ X}

open scoped symmDiff
open MeasurableSpace

theorem K_antitone (hsub : m.comap e ≤ m) :
    Antitone fun n : ℕ => m.comap (e^[n]) := by
  refine antitone_nat_of_succ_le fun n => ?_
  simpa only [comap_comp,Function.iterate_succ'] using
    (comap_mono (g := e^[n]) hsub)

theorem K_monotone (hsub : m.comap e ≤ m) :
    Monotone fun n : ℕ => m.comap (e.symm^[n]) := by
  have hi : m ≤ m.comap e.symm := by
    have hc := comap_mono (g := e.symm) hsub
    rw [comap_comp, show e ∘ e.symm = id from e.right_inv.id, MeasurableSpace.comap_id] at hc
    exact hc
  refine monotone_nat_of_le_succ fun n => ?_
  simpa only [comap_comp,Function.iterate_succ'] using
    (comap_mono (g := e.symm^[n]) hi)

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

/-- Membership in each completed algebra permits a different version at every time. -/
def InTail (μ : Measure X) (F : ℕ → MeasurableSpace X) (A : Set X) : Prop :=
  ∀ k, ∃ U : Set X, MeasurableSet[F k] U ∧ U =ᵐ[μ] A

omit [IsProbabilityMeasure μ] in
theorem tail_version {F : ℕ → MeasurableSpace X} (hf : Antitone F) {A : Set X}
    (h : InTail μ F A) : ∃ U : Set X, MeasurableSet[⨅ k, F k] U ∧ U =ᵐ[μ] A := by
  choose S hs he using h
  let U (k : ℕ) := ⋃ n : ℕ, ⋂ j : ℕ, ⋂ (_ : n+k ≤ j), S j
  refine ⟨U 0,measurableSet_iInf.mpr ?_,?_⟩
  · intro k
    have eq : U 0 = U k := by
      ext x
      simp only [U,mem_iUnion,mem_iInter]
      constructor
      · rintro ⟨n,hn⟩
        exact ⟨n,fun j hj => hn j (by omega)⟩
      · rintro ⟨n,hn⟩
        exact ⟨n+k,fun j hj => hn j (by omega)⟩
    rw [eq]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun hj => hf (show k ≤ j by omega) _ (hs j)
  · have hh : ∀ᵐ x ∂μ, ∀ j, x ∈ S j ↔ x ∈ A := ae_all_iff.mpr he
    filter_upwards [hh] with x hx
    simp only [U,mem_iUnion,mem_iInter]
    exact ⟨fun ⟨n,hn⟩ => (hx n).mp (hn n (by omega)),fun ha => ⟨0,fun j _ => (hx j).mpr ha⟩⟩

/-- A generating one-sided algebra with trivial completed remote future. -/
structure KCriterion {Y : Type*} (m : MeasurableSpace Y) [M : MeasurableSpace Y]
    (μ : Measure Y) (e : Y ≃ᵐ Y) : Prop where
  preserving : MeasurePreserving e μ μ
  sub : m ≤ M
  nested : m.comap e ≤ m
  generates : (⨆ k : ℕ, m.comap (e.symm^[k])) = M
  trivial : ∀ A, InTail μ (fun k => m.comap (e^[k])) A → μ A = 0 ∨ μ A = 1

theorem K_of_pinsker (he : MeasurePreserving e μ μ) (ha : Measurable a)
    (hg : generated e a = mX)
    (hp : ∀ B : Set X, MeasurableSet B → rate μ e (binary B) = 0 → μ B = 0 ∨ μ B = 1) :
    KCriterion (alg a ⊔ future e a) μ e := by
  have hm := sup_le ha.comap_le (future_le e.measurable ha)
  have hn : (alg a ⊔ future e a).comap e ≤ alg a ⊔ future e a :=
    (future_shift e a).le.trans le_sup_right
  refine ⟨he,hm,hn,hg,?_⟩
  intro A hA
  obtain ⟨U,hU,h⟩ := tail_version (K_antitone hn) hA
  rw [← measure_congr h]
  have hi := measurableSet_iInf.mp hU 0
  have hu : MeasurableSet U := by
    apply hm U
    have h0 : (alg a ⊔ future e a).comap (e^[0]) = alg a ⊔ future e a := comap_id
    exact h0 ▸ hi
  apply hp U hu
  apply tail_rate_zero he e.measurableEmbedding ha (binary_meas hu)
    (rate_generated he ha (binary_meas hu) (by rw [hg]; exact (binary_meas hu).comap_le))
  apply Measurable.comap_le
  exact measurable_const.indicator hU

end FlowEntropy
end
