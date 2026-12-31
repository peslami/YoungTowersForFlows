import Flows.Ergodic.Decreasing
import ErgodicTheory.Entropy.Kolmogorov

/-! # Mixing from the one-sided generating algebra criterion

First approximate the second set by a set in a fixed translate of the
one-sided algebra. Decreasing conditional projections control the moving
intersection, and invariance bounds the two approximation errors. -/

open MeasureTheory Filter Set Function
open scoped Topology ENNReal
noncomputable section
namespace FlowEntropy
variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
variable {e : X ≃ᵐ X}

open scoped symmDiff
open MeasurableSpace

variable [IsProbabilityMeasure μ]

theorem mixing_window (he : MeasurePreserving e μ μ) (hm : m ≤ mX)
    (hsub : m.comap e ≤ m)
    (htail : ∀ s : Set X, MeasurableSet[⨅ n : ℕ, m.comap (e^[n])] s → μ s = 0 ∨ μ s = 1)
    {A C : Set X} (ha : MeasurableSet A) {k : ℕ} (hc : MeasurableSet[m.comap (e.symm^[k])] C) :
    Tendsto (fun n => μ.real (A ∩ (e^[n]) ⁻¹' C)) atTop (𝓝 (μ.real A * μ.real C)) := by
  have hc' : MeasurableSet C :=
    ((comap_mono hm).trans (e.symm.measurable.iterate k).comap_le) _ hc
  apply (tendsto_add_atTop_iff_nat k).mp
  refine moving_inter (K_antitone hsub) (by simpa using hm) htail ha ?_
    (fun n => (he.iterate (n+k)).measureReal_preimage hc'.nullMeasurableSet)
  intro n
  obtain ⟨U,hU,rfl⟩ := hc
  refine ⟨U,hU,?_⟩
  rw [← preimage_comp,add_comm,iterate_add,← comp_assoc,show (e.symm^[k]) ∘ (e^[k]) = id from (e.left_inv.iterate k).id,id_comp]

theorem mixing_of_K (he : MeasurePreserving e μ μ) (hm : m ≤ mX)
    (hsub : m.comap e ≤ m)
    (hgen : (⨆ n : ℕ, m.comap (e.symm^[n])) = mX)
    (htail : ∀ s : Set X, MeasurableSet[⨅ n : ℕ, m.comap (e^[n])] s → μ s = 0 ∨ μ s = 1)
    (A B : Set X) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Tendsto (fun n => μ (A ∩ (e^[n]) ⁻¹' B)) atTop (𝓝 (μ A * μ B)) := by
  apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul]
  change Tendsto (fun n => μ.real (A ∩ (e^[n]) ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,C,hc,hd⟩ := approx_iSup μ (K_monotone hsub) hgen hb (show 0 < ε/3 by positivity)
  have hc' : MeasurableSet C :=
    ((comap_mono hm).trans (e.symm.measurable.iterate k).comap_le) _ hc
  filter_upwards [Metric.tendsto_nhds.mp (mixing_window he hm hsub htail ha hc)
    (ε/3) (by positivity)] with n hn
  have h₁ : dist (μ.real (A ∩ (e^[n]) ⁻¹' B)) (μ.real (A ∩ (e^[n]) ⁻¹' C)) ≤
      μ.real (B ∆ C) := by
    rw [Real.dist_eq]
    have hm' := he.iterate n
    refine (abs_measureReal_sub_le_measureReal_symmDiff (ha.inter (hm'.measurable hb)).nullMeasurableSet
      (ha.inter (hm'.measurable hc')).nullMeasurableSet).trans ?_
    rw [← inter_symmDiff_distrib_left,← preimage_symmDiff]
    refine (measureReal_mono inter_subset_right).trans ?_
    exact (hm'.measureReal_preimage (hb.symmDiff hc').nullMeasurableSet).le
  have h₂ : dist (μ.real A * μ.real C) (μ.real A * μ.real B) ≤ μ.real (B ∆ C) := by
    rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg measureReal_nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (show μ.real A ≤ 1 from (measureReal_mono (subset_univ A)).trans (by simp))).trans
      (abs_measureReal_sub_le_measureReal_symmDiff hb.nullMeasurableSet hc'.nullMeasurableSet)
  refine (dist_triangle4 _ (μ.real (A ∩ (e^[n]) ⁻¹' C)) (μ.real A * μ.real C) _).trans_lt ?_
  exact lt_of_le_of_lt (add_le_add (add_le_add h₁ hn.le) h₂) (by linarith)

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

theorem KCriterion.mixes (h : KCriterion m μ e) (A B : Set X)
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Tendsto (fun k => μ (A ∩ e^[k] ⁻¹' B)) atTop (𝓝 (μ A * μ B)) := by
  apply mixing_of_K h.preserving h.sub h.nested h.generates _ A B ha hb
  exact fun S hs => h.trivial S fun k => ⟨S,measurableSet_iInf.mp hs k,by rfl⟩

end FlowEntropy
end
