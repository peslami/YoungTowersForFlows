module

public import Flows.Anosov.Records.RecordsRatio

/-! # Summing inverse powers of record scales -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} {Q : Set X} {n k : ℕ} {x : X}
    {h : ℕ → X → ℝ} {cell : ℕ → X → Set X} {D : ℝ}

variable {A c a d θ W : ℝ}

/-- Earlier record.
Apply exponential separation from the last scale. -/
theorem earlier_scale (hA : 0 < A) (ha : 0 < a) (hd : 0 < d)
    (hW : 0 < W) (ht : 0 < θ) (k : ℕ) (h : a*d ≤ A*exp (-(c*k))*W) :
    (d/W)^θ ≤ (A^θ * a^(-θ)) * exp (k * (-(c*θ))) := by
  have he : d/W ≤ A*a⁻¹*exp (-(c*k)) := by
    rw [div_le_iff₀ hW,← mul_le_mul_iff_right₀ ha]
    refine h.trans_eq ?_
    field_simp
  refine (Real.rpow_le_rpow (div_nonneg hd.le hW.le) he ht.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity)
    (by positivity),← Real.exp_mul,Real.inv_rpow ha.le,Real.rpow_neg ha.le,
    show -(c*k)*θ = k*(-(c*θ)) by ring]

/-- Series bound.
Sum the geometric estimate over all earlier times. -/
def scaleBound (A c θ : ℝ) := A^θ * ∑' j : ℕ, exp (j * (-(c*θ)))

/-- Scale sum.
Use distinct block times to sum each contribution once. -/
theorem scale_sum {I : Type} {t : I → ℕ} {s : I → ℝ}
    (hi : Function.Injective t) (hA : 0 < A) (hc : 0 < c)
    (ha : 0 < a) (hd : 0 < d) (ht : 0 < θ) (hs : ∀ i, a*d ≤ s i)
    (hu : ∀ i j, t i ≤ t j → s j ≤ A*exp (-(c*↑(t j-t i)))*s i) :
    Summable (fun i => (d/s i)^θ) ∧
    (∑' i, (d/s i)^θ) ≤ scaleBound A c θ * a^(-θ) := by
  classical
  let g (k : ℕ) := exp (k * (-(c*θ)))
  have hg : Summable g := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr (mul_pos hc ht))
  have hp (k) : 0 ≤ g k := (exp_pos _).le
  have hw (i) := (mul_pos ha hd).trans_le (hs i)
  have hb (S : Finset I) : ∑ i ∈ S, (d/s i)^θ ≤ scaleBound A c θ * a^(-θ) := by
    rcases S.eq_empty_or_nonempty with he|he
    · rw [he,Finset.sum_empty]
      have hnn : 0 ≤ ∑' k : ℕ, exp (k * (-(c*θ))) := tsum_nonneg hp
      unfold scaleBound
      positivity
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image S t he
    let l (i : I) := t j - t i
    have hinj : Set.InjOn l S := by
      intro i h₁ i' h₂ heq
      apply hi
      have h₃ := hj i h₁
      have h₄ := hj i' h₂
      unfold l at heq
      omega
    have he' := hg.sum_le_tsum (S.image l) fun k _ => hp k
    rw [Finset.sum_image hinj] at he'
    calc
      _ ≤ ∑ i ∈ S, (A^θ*a^(-θ))*g (l i) := Finset.sum_le_sum fun i h =>
        earlier_scale hA ha hd (hw i) ht _ ((hs j).trans (hu i j (hj i h)))
      _ = (A^θ*a^(-θ))*∑ i ∈ S, g (l i) := (Finset.mul_sum _ _ _).symm
      _ ≤ (A^θ*a^(-θ))*∑' k, g k := mul_le_mul_of_nonneg_left he' (by positivity)
      _ = _ := by unfold scaleBound g; ring
  have hf := summable_of_sum_le (fun i => Real.rpow_nonneg (div_nonneg hd.le (hw i).le) θ) hb
  exact ⟨hf,le_of_tendsto hf.hasSum (Filter.Eventually.of_forall hb)⟩

end Flows.Anosov.Records
