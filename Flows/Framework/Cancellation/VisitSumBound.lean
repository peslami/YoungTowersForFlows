module

public import Flows.Framework.Cancellation.VisitRestriction

/-! # Summing the contributions of the visits -/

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


variable {δ θ ξ : ℝ}

/-- Splitting the sum over visits.
Use the coarse estimate only before the initial length. -/
theorem split_visits {u : ℕ → ℝ} {N start : ℕ} (hs : start ≤ N)
    (hb : 0 ≤ b) (h₁ : ∀ i < start, u i ≤ 2*A^2)
    (h₂ : ∀ i, start ≤ i → i < N → u i ≤ b*A^2) :
    ∑ i ∈ Finset.range N, u i ≤ (2*start+N*b)*A^2 := by
  have hu := Finset.sum_le_sum (s := Finset.range start) fun i hi =>
    h₁ i (Finset.mem_range.mp hi)
  have hv := Finset.sum_le_sum (s := Finset.range (N-start)) fun i hi =>
    h₂ (start+i) (by omega) (by have := Finset.mem_range.mp hi; omega)
  rw [← Nat.add_sub_of_le hs,Finset.sum_range_add,Nat.add_sub_of_le hs]
  refine (add_le_add hu hv).trans ?_
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have he : ((N-start:ℕ):ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ b*A^2 by positivity)]

/-- Contribution before the initial length.
Remove the visit condition and use the growth estimate for
the full weight up to the end of the block. -/
theorem early_visit (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n k : ℕ) (he : 0 ≤ η) (he' : η ≤ 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    {N i : ℕ} (hg : Real.exp (H.C*ε.val*N) ≤ 2) (hi : i ≤ N) :
    let A := widthEnvelope θ (fun j => V.entryWidth (V.visitMeasure H ε) B v n j η) k
    productHeight (V.atVisit H ε i) (V.entryDifference B v n k η t)^2 ≤ 2*A^2 := by
  intro A
  obtain ⟨hm,hb⟩ := V.entryDifference_bounds h hv n k η ht.1
  have ht₀ := ht.1
  have hj := (HeightBound.product (m := V.visitMeasure H ε) hm hb (by positivity)).1
  have hu := productHeight_sq_le (Real.exp_pos _).le
    ((V.atVisit_le H ε i).trans (V.visitMeasure_iterate H ε i)) hj
  have hp := H.upper_pos
  have hε := ε.property.1
  have hx := (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (by positivity : 0 ≤ H.C*ε.val))).trans hg
  have hw := ((V.entryWidth_bounds (m := V.visitMeasure H ε) h hv hc ha he he' n k).2 t ht).2
  exact hu.trans (mul_le_mul hx (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (hw.trans (widthEnvelope_self θ (fun j => V.entryWidth (V.visitMeasure H ε) B v n j η) k)) 2) (sq_nonneg _) (by norm_num))

/-- Visit sum under near equality.
After the initial returns combine the norm on the distinguished
set with the sum of losses over the entire base. -/
theorem visit_sum_bound (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ) (hz : MeasurableSet Z)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n k N : ℕ) {start : ℕ} (hs : start ≤ N)
    (he : 0 ≤ η) (he' : η ≤ 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hd : 0 < δ) (hd' : δ < 1/2) (hg : Real.exp (H.C*ε.val*N) ≤ 1+δ) :
    let m := V.visitMeasure H ε
    let A := widthEnvelope θ (fun j => V.entryWidth m B v n j η) k
    let W := fun j => V.entryDifference B v n j η t
    (1-δ)*A ≤ productHeight m (W (k+N)) →
    (∀ j, k+start ≤ j → j ≤ k+N → productHeight (m.restrict (Z ×ˢ univ)) (W j) ≤ ξ*A) →
    ∑ i ∈ Finset.range N, productHeight (V.atVisit H ε i) (W k)^2 ≤
      (2*start+N*(ξ^2+5*δ))*A^2 := by
  intro m A W hy hx
  refine split_visits hs (by positivity) (fun i hi =>
    V.early_visit h H ε hv hc ha n k he he' ht (hg.trans (by linarith)) (hi.le.trans hs)) ?_
  intro i hi hi'
  have hl := (V.near_losses h H ε hv hc ha n k N he he' ht hd hd' hg hy hi'.le).2
  have hu := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hx (k+i) (by omega) (by omega)) 2
  exact (V.atVisit_losses H ε h hz hv hc ha n k i η ht.1).trans
    ((add_le_add hu hl).trans_eq (by ring))

end
end Flows.Framework.YoungStructure.Realization
