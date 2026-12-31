module

public import Flows.Anosov.Records.RecordsDistortion
public import Flows.Anosov.Visits.VisitsThrough
public import Flows.Anosov.RelativeMotion.RelativeDiscount

/-! # Control of the improper integral across a cell -/

@[expose] public section
open Set Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Visits Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {l η H B b : ℝ} {F : M → ℝ}

/-- Sampled exponential.
Bound one sample by the improper integral. -/
theorem improper_sample (hf : Continuous F) (hb : ∀ p, |F p| ≤ B) (x : M) (i : ℕ) :
    ENNReal.ofReal (exp (total A F i x)) ≤ ENNReal.ofReal (exp B) * improper A F x := by
  have h := (improper_series A hf hb ((abs_nonneg _).trans (hb x)) x).1
  refine le_trans ?_ (mul_le_mul_right h (ENNReal.ofReal (exp B)))
  rw [← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    add_neg_cancel,exp_zero,ENNReal.ofReal_one,one_mul]
  exact le_tsum (fun n : ℕ => ENNReal.ofReal (exp (total A F n x))) i

/-- Passage through a cell.
Separate the contribution after the terminal time using distortion. -/
theorem through_cell (A : Flow M) (he : 0 < η) (hf : Framework.HolderControl F η B)
    (hl : 0 < l) (hb : 0 < b) :
    ∃ L : ℝ, 0 < L ∧ exp B ≤ L ∧
      ∀ (I : ArcCell) (γ : ℝ → M), A.UnstableSegment γ I.left I.right →
      ∀ (K : ℕ) (P : ArcPartitions I (fun n => travelled A γ I.left (K*n)) l)
        (n : ℕ), ∀ Q ∈ (P.atBlock n).cells,
        (∃ x ∈ Q.closed, improper A F (γ x) ≤ ENNReal.ofReal b) →
        ∀ y ∈ Q.closed,
          let g := improper A F (A.act (K*n:ℕ) (γ y))
          g ≠ ∞ → improper A F (γ y) ≤ ENNReal.ofReal (L * (1 + g.toReal)) := by
  obtain ⟨C,c,hC,hc,hh⟩ := from_terminal A
  let D := B*(C*(2*l))^η*(c*η)⁻¹
  let U := exp B * b
  refine ⟨max (exp B) (exp D * U),(exp_pos _).trans_le (le_max_left _ _),
    le_max_left _ _,?_⟩
  rintro I γ h K P n Q hq ⟨x,hx,hb'⟩ y hy g hg
  have ht := through_arc hf he (Nat.cast_nonneg (K*n)) (C := C*(2*l)) (by positivity) hc
    (hh I γ h l K P n Q hq y hy x hx _ le_rfl)
  have hu : b ≤ U := le_mul_of_one_le_left hb.le (one_le_exp hf.nonneg)
  have hp := improper_sample (A := A) (hf.continuous he) (fun x => (Real.norm_eq_abs _).symm.trans_le (hf.bound x)) (γ x) (K*n)
  have hu' : ENNReal.ofReal (exp (total A F (K*n:ℕ) (γ x))) ≤ ENNReal.ofReal U := by
    unfold U
    rw [ENNReal.ofReal_mul (exp_pos _).le]
    exact hp.trans (mul_le_mul_right hb' _)
  refine ht.trans (le_trans ?_ (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_right (exp B) (exp D * U)) (by positivity))))
  rw [mul_assoc (exp D),mul_add U,mul_one,ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_add (hb.le.trans hu) (by have := hb.le.trans hu; positivity),
    ENNReal.ofReal_mul (hb.le.trans hu),ENNReal.ofReal_toReal hg]
  exact mul_le_mul_right (add_le_add (hb'.trans (ENNReal.ofReal_le_ofReal hu))
    (mul_le_mul_left hu' g)) _

end Flows.Anosov.Records
