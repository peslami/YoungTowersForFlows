module

public import Flows.Framework.Cancellation.SmallVisits

/-! # Weighted losses at the distinguished set -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} [IsFiniteMeasure π₀]
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
variable {G : Boxes.Data X Y} {b ρ σ A : ℝ} {k : ℕ}
    {q : Measure ((X × X) × (ℕ → ι))}

open EndpointBounds


variable (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)

/-- Weight at a specified visit.
Use the original weight at the iterated future and retain only
the points visiting the distinguished set at that time. -/
def atVisit (i : ℕ) := V.weightedBase
  ((fun x => ENNReal.ofReal (Z.indicator (H.w ε) x)) ∘ T.F^[i])

/-- Initial visit.
At time zero the weighted measure is the original restriction. -/
theorem atVisit_zero (hz : MeasurableSet Z) :
    V.atVisit H ε 0 = (V.visitMeasure H ε).restrict (Z ×ˢ univ) := by
  have hs : MeasurableSet (Z ×ˢ (univ : Set (ℕ → ι))) := hz.prod MeasurableSet.univ
  have he : (fun p : X × (ℕ → ι) => ENNReal.ofReal (Z.indicator (H.w ε) p.1)) =
      (Z ×ˢ univ).indicator (fun p => ENNReal.ofReal (H.w ε p.1)) := by
    funext p
    by_cases hp : p.1 ∈ Z <;> simp [Set.indicator,hp]
  ext S hS
  simp only [atVisit,iterate_zero,comp_id,visitMeasure,weightedBase,he]
  rw [Measure.restrict_apply hS,withDensity_apply _ hS,withDensity_apply _ (hS.inter hs),
    lintegral_indicator hs,Measure.restrict_restrict hs,inter_comm]

/-- Domination at each visit.
Dropping the indicator increases the measure. -/
theorem atVisit_le (i : ℕ) :
    V.atVisit H ε i ≤ V.weightedBase ((fun x => ENNReal.ofReal (H.w ε x)) ∘ T.F^[i]) := by
  apply withDensity_mono
  refine Eventually.of_forall fun p => ?_
  simp only [comp_apply]
  by_cases hx : T.F^[i] p.1 ∈ Z <;> simp [Set.indicator,hx]

/-- Restricted loss comparison.
Bound every discarded term using the unrestricted weight
at the same remaining time. -/
theorem atVisit_losses (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hz : MeasurableSet Z) (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n k i : ℕ) (η : ℝ) (ht : 0 < t) :
    let W := fun j => V.entryDifference B v n j η t
    productHeight (V.atVisit H ε i) (W k) ^ 2 ≤
      productHeight ((V.visitMeasure H ε).restrict (Z ×ˢ univ)) (W (k+i)) ^ 2 +
        V.visitLossSum H ε B v n k i η t := by
  intro W
  have hn : ∀ x, 0 ≤ Z.indicator (H.w ε) x :=
    indicator_nonneg (fun x _ => zero_le_one.trans (H.lower ε x))
  let _ : IsFiniteMeasure (V.weightedBase (fun x => ENNReal.ofReal (Z.indicator (H.w ε) x))) := by
    change IsFiniteMeasure (V.atVisit H ε 0)
    rw [V.atVisit_zero H ε hz]
    infer_instance
  rw [← V.atVisit_zero H ε hz]
  refine (V.entry_losses h hv hc ha n k i η ht ((H.measurable ε).indicator hz) hn).le.trans
    (add_le_add le_rfl ?_)
  apply Finset.sum_le_sum
  intro e _
  have hj := (V.loss_square h H ε hv hc ha n (k+e) η ht).2
  have hm := Measure.prod_mono (V.visitMeasure_iterate H ε (i-e-1)) (le_refl (volume : Measure ℝ))
  rw [Measure.prod_smul_left] at hm
  have hi := (hj.smul_measure ENNReal.ofReal_ne_top).mono_measure hm
  have hu := productHeight_sq_le (n := V.atVisit H ε (i-e-1)) zero_le_one
    (by rw [ENNReal.ofReal_one,one_smul]; exact V.atVisit_le H ε (i-e-1)) hi
  exact hu.trans_eq (one_mul _)

end
end Flows.Framework.YoungStructure.Realization
