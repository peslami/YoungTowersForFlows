module

public import Flows.Framework.Towers.BlockCount

/-! # Contraction, distortion and time estimates for blocks

The contraction factor for a block is the corresponding power of
the original factor. The extra incomplete returns can only improve
the stable estimate.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
variable [MetricSpace X] {B : BranchData X Y ι} {q : ι → X → ℝ} {lam ζ C : ℝ}

/-- Inverse contraction. Keep the distance between
the original futures in the estimate. -/
theorem BranchData.back_contract (h0 : 0 ≤ lam)
    (hc : ∀ i x y, dist (B.inverse i x) (B.inverse i y) ≤ lam * dist x y)
    (w : List ι) (x y : X) :
    dist (B.back w x) (B.back w y) ≤ lam ^ w.length * dist x y := by
  induction w generalizing x y with
  | nil => simp [BranchData.back]
  | cons i w ih =>
    rw [List.length_cons,pow_succ,mul_assoc]
    exact (ih _ _).trans (mul_le_mul_of_nonneg_left (hc i x y) (pow_nonneg h0 _))

/-- Block distortion. A single constant suffices
for every word length. -/
theorem Past.Distortion.block (d : Distortion B q lam ζ C) (F : X → X)
    {k : ℕ} (hk : 0 < k) {L : ℝ} (hl : distortionBound lam ζ C ≤ L) :
    Distortion (B.block F k) (blockWeight B q k) (lam ^ k) ζ L where
  diameter := d.diameter
  positive w := weight_pos B q d.positive (List.ofFn w)
  factor := pow_pos d.factor k
  strict := pow_lt_one₀ d.factor.le d.strict hk.ne'
  exponent := d.exponent
  constant := d.geometric.1.trans hl
  contracts w x y := by
    simpa only [BranchData.block,List.length_ofFn] using
      BranchData.back_contract d.factor.le d.contracts (List.ofFn w) x y
  logs w x y := (d.finite (List.ofFn w) x y).trans
    (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg dist_nonneg _))

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
    {b u : X × Y → M} {D U : PartialReturn X}

/-- Grouped time estimates. The two backward
estimates depend only on the unchanged origins. -/
theorem TimeEstimates.block (h : TimeEstimates ψ b u D lam ζ C)
    (h0 : 0 ≤ lam) (h1 : lam < 1) (hc : 0 ≤ C) {L : ℝ} (hl : C ≤ L)
    {k : ℕ} (hk : 0 < k) (hf : U.F = D.F^[k]) (hr : U.r = elapsed D.F D.r k)
    (hd : ∀ x, x ∈ U.domain ↔ D.valid x k) :
    TimeEstimates ψ b u U (lam ^ k) ζ L where
  stable g hg x y v t ht := by
    rw [D.count_blocks k hk U hf hr hd x ht,← pow_mul]
    exact (h.stable g hg x y v t ht).trans (mul_le_mul hl
      (pow_le_pow_of_le_one h0 h1.le (Nat.mul_div_le _ _))
      (pow_nonneg h0 _) (hc.trans hl))
  unstable g hg x z y t ht := (h.unstable g hg x z y t ht).trans
    (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg dist_nonneg _))
  shift g hg x y s a ha := (h.shift g hg x y s a ha).trans
    (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg (abs_nonneg _) _))

end Flows.Framework
