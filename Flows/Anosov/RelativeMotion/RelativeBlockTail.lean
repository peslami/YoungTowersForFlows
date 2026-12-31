module

public import Flows.Anosov.RelativeMotion.RelativeBlockRemainder

/-! # Estimates beyond a fixed initial block -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {P : Parameters A} {n m : ℕ} {R : Slice U n P.r}
    {S : Itinerary A n} {x y z a b c d l G : ℝ} {J : Set ℝ} {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Tail constant.
Combine the terminal bound with the estimates on mixed terms. -/
def Parameters.tail (P : Parameters A) (G l : ℝ) :=
  max (P.termBound G) (P.discount G l * P.L^P.α)

/-- Last term.
Use the positive lower bound on the terminal width. -/
theorem AtReference.last_bound (h : AtReference P R S x y J w j G)
    (hw : Reached (P := P) R S c d l) (ha : a ∈ R.I) (hb : b ∈ R.I) (hz : z ∈ J) :
    |remainder S a b z - w z * remainder S a b y| ≤
      P.tail G l * (P.q^n*j n) * (d-c) := by
  have ht := h.discount hw ha hb hz (h.ratios n le_rfl z hz).2
  have hu : dist (coord S.f n b) (coord S.f n a) ≤ P.L := by
    simpa using (P.widths U n R S h.tracked n le_rfl).1 _ hb _ ha
  have hd := sub_pos.mpr hw.order
  have hs := P.stable_nonneg h.bound hw.positive
  have h₁ := P.constant
  have h₂ := P.error
  have h₃ := P.length
  have h₄ := h.positive n
  have h₅ := P.positive
  have h₆ : 0 ≤ P.discount G l := by unfold Parameters.discount Parameters.direct; positivity
  refine ht.trans ?_
  rw [mul_right_comm (P.discount G l),mul_right_comm _ (d-c)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hu P.interval.le) h₆).trans
      (le_max_right _ _)) (by positivity)) hd.le

/-- Tail estimate.
Keep the initial width and the discounted Jacobian sum in the bound. -/
theorem AtReference.tail_bound (h : AtReference P R S x y J w j G)
    (hw : Reached (P := P) R S c d l) (hm : m ≤ n) (ho : OrdConnected R.I)
    (ha : a ∈ R.I) (hb : b ∈ R.I) (hz : z ∈ J) (he : |b-a| = d-c) :
    |removed U w y a b z -
      (∫ u in a..b, ∑ i ∈ Finset.range m, (term S i u z - w z * term S i u y))| ≤
      P.tail G l * (∑ i ∈ Finset.Ico m (n+1), P.q^i*j i) * (d-c) := by
  have ht := (h.integrated (ho.uIcc_subset ha hb) hz (I := Finset.Ico m n)
    (fun _ hi => (Finset.mem_Ico.mp hi).2)).2.2
  rw [he] at ht
  have hd := sub_pos.mpr hw.order
  have hn : 0 ≤ ∑ i ∈ Finset.Ico m n, P.q^i*j i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (pow_nonneg P.positive.le _) (h.positive i).le)
  rw [h.split hm ho ha hb hz,Finset.sum_Ico_succ_top hm,mul_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hn) hd.le))
    (h.last_bound hw ha hb hz))

end Flows.Anosov.Relative
