module

public import Flows.Framework.Cancellation.VisitGrowth

/-! # Control of losses from near equality at the last visit -/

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

variable {δ θ : ℝ}

/-- Available loss under near equality.
Compare the lower bound propagated from the end of the
block with the upper bound coming from its start. -/
theorem near_square {x y E : ℝ} (hd : 0 < δ) (hd' : δ < 1/2) (ha : 0 ≤ A)
    (hy : (1-δ)*A ≤ y) (hx : y ≤ (1+δ)*x)
    (hu : x^2 + E ≤ (1+δ)*A^2) :
    (1-2*δ)*A ≤ x ∧ E ≤ 5*δ*A^2 := by
  have hl : (1-2*δ)*A ≤ x := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+δ)
    refine le_trans ?_ (hy.trans hx)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg δ]) ha
  have hs := pow_le_pow_left₀ (mul_nonneg (by linarith) ha) hl 2
  refine ⟨hl,?_⟩
  nlinarith [sq_nonneg (δ*A)]

/-- Small visit parameter for a fixed block.
After the length is chosen, require the total growth
of the weight to be at most one plus the tolerance. -/
theorem visit_parameter (H : Visits.Family T.F Z T.ν) (N : ℕ) (hd : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) H.δ, ε.val ≤ ε₀ →
      Real.exp (H.C*ε.val*N) ≤ 1+δ := by
  have hp := H.upper_pos
  have hl := Real.log_pos (show 1 < 1+δ by linarith)
  refine ⟨Real.log (1+δ)/(H.C*(N+1)),by positivity,fun ε he => ?_⟩
  have hε := ε.property.1
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp]
  have hx := (le_div_iff₀ (by positivity : 0 < H.C*((N:ℝ)+1))).mp he
  nlinarith [mul_pos hp hε]

/-- Sum of losses for a prefix.
Keep the weight of each discarded profile transported by
exactly the remaining number of steps. -/
def visitLossSum (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (B : Boxes.Data X (ℕ → ι)) (v : X → ℝ → ℝ) (n k i : ℕ) (η t : ℝ) :=
  ∑ e ∈ Finset.range i,
    productHeight (V.weightedBase ((fun x => ENNReal.ofReal (H.w ε x)) ∘ T.F^[i-e-1]))
      (V.entryLoss B v n (k+e) η t) ^ 2

/-- Loss bound along every prefix.
The near equality involves one fixed increment. Growth
from an intermediate index gives a lower bound for that
same increment throughout the block. -/
theorem near_losses (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n k N : ℕ) (he : 0 ≤ η) (he' : η ≤ 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hd : 0 < δ) (hd' : δ < 1/2)
    (hg : Real.exp (H.C*ε.val*N) ≤ 1+δ)
    (hy : (1-δ)*widthEnvelope θ (fun j => V.entryWidth (V.visitMeasure H ε) B v n j η) k ≤
      productHeight (V.visitMeasure H ε) (V.entryDifference B v n (k+N) η t))
    {i : ℕ} (hi : i ≤ N) :
    let m := V.visitMeasure H ε
    let A := widthEnvelope θ (fun j => V.entryWidth m B v n j η) k
    (1-2*δ)*A ≤ productHeight m (V.entryDifference B v n (k+i) η t) ∧
      V.visitLossSum H ε B v n k i η t ≤ 5*δ*A^2 := by
  intro m A
  have hx := V.difference_growth h H ε hv hc ha n (k+i)
    (show N-i ≤ N by omega) η ht.1
  rw [show k+i+(N-i) = k+N by omega] at hx
  have hk : productHeight m (V.entryDifference B v n k η t) ≤ A :=
    ((V.entryWidth_bounds (m := m) h hv hc ha he he' n k).2 t ht).2.trans
      (widthEnvelope_self θ (fun j => V.entryWidth m B v n j η) k)
  have hp := H.upper_pos
  have hε := ε.property.1
  have hs := (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (by positivity : 0 ≤ H.C*ε.val))).trans hg
  refine near_square hd hd' ((Real.sqrt_nonneg _).trans hk) hy
    (hx.trans (mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg _))) ?_
  exact (V.visit_losses h H ε hv hc ha n k i η ht.1).trans
    (mul_le_mul hs (pow_le_pow_left₀ (Real.sqrt_nonneg _) hk 2) (sq_nonneg _) (by positivity))

/-- Individual discarded profile.
At the last return of a prefix the remaining number of
steps is zero, so its weight is the original visit weight. -/
theorem near_loss (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (n k N : ℕ) (he : 0 ≤ η) (he' : η ≤ 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hd : 0 < δ) (hd' : δ < 1/2)
    (hg : Real.exp (H.C*ε.val*N) ≤ 1+δ)
    (hy : (1-δ)*widthEnvelope θ (fun j => V.entryWidth (V.visitMeasure H ε) B v n j η) k ≤
      productHeight (V.visitMeasure H ε) (V.entryDifference B v n (k+N) η t))
    {i : ℕ} (hi : i < N) :
    let m := V.visitMeasure H ε
    let A := widthEnvelope θ (fun j => V.entryWidth m B v n j η) k
    productHeight m (V.entryLoss B v n (k+i) η t) ≤ Real.sqrt (5*δ)*A := by
  intro m A
  have hx := (V.near_losses h H ε hv hc ha n k N he he' ht hd hd' hg hy
    (Nat.succ_le_of_lt hi)).2
  have hw : 0 ≤ A := (V.width_nonneg h H ε hv hc ha n k he he').trans
    (widthEnvelope_self θ (fun j => V.entryWidth m B v n j η) k)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  refine le_trans ?_ hx
  unfold visitLossSum
  rw [Finset.sum_range_succ,show i+1-i-1 = 0 by omega]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end
end Flows.Framework.YoungStructure.Realization
