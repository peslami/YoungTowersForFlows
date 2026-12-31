module

public import Flows.Framework.Recovery.WeightedHeight
public import Flows.Framework.Profiles.ProfileShift
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Absolute integrability from the exponential height norm -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
namespace WeightedHeight
open scoped Topology

/-- Integrable inverse weight.
On the two half-lines the square of the inverse weight is an
ordinary exponential with opposite signs in the exponent. -/
theorem inverse_square (ha : 0 < a) :
    Integrable (fun s : ℝ => Real.exp (-(a*|s|))^2) := by
  have hl : IntegrableOn (fun s : ℝ => Real.exp (-(a*|s|))^2) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic (show 0 < 2*a by positivity) 0).congr_fun ?_ measurableSet_Iic
    intro s hs
    dsimp only
    rw [abs_of_nonpos (mem_Iic.mp hs),← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hr : IntegrableOn (fun s : ℝ => Real.exp (-(a*|s|))^2) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (show -(2*a) < 0 by linarith) 0).congr_fun ?_ measurableSet_Ioi
    intro s hs
    dsimp only
    rw [abs_of_pos (mem_Ioi.mp hs),← Real.exp_nat_mul]
    push_cast
    ring_nf
  simpa using hl.union hr

/-- Absolute height integral.
The constant depends only on the exponent. Translation of
Lebesgue measure removes the displacement from that constant. -/
theorem integral (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ) (d K : ℝ), Measurable f →
      WeightedHeight f a d K → Integrable f ∧ (∫ s, |f s|) ≤ C*K := by
  let v (s : ℝ) := Real.exp (-(a*|s|))^2
  let C := 1 + ∫ s, v s
  have hv : Integrable v := inverse_square ha
  have hc : 0 < C := add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ => sq_nonneg _)
  refine ⟨C,hc,fun f d K hm h => ?_⟩
  have hi : Integrable (fun s => v (s+d)) :=
    (measurePreserving_add_right volume d).integrable_comp_of_integrable hv
  have he (L : ℝ) (hl : K < L) : Integrable f ∧ (∫ s, |f s|) ≤ C*L := by
    have hp := h.1.trans_lt hl
    let u (s : ℝ) := Real.exp (a*|s+d|)*f s
    let w (s : ℝ) := u s ^ 2 / L + v (s+d)*L
    have hu : HeightBound u L := HeightBound.mono h hl.le
    have hw : Integrable w := (hu.2.1.div_const L).add (hi.mul_const L)
    have hb (s : ℝ) : |f s| ≤ w s := by
      let z := Real.exp (-(a*|s+d|))
      have hz : z * |u s| = |f s| := by
        unfold z u
        rw [abs_mul,abs_of_pos (Real.exp_pos _),← mul_assoc,← Real.exp_add,neg_add_cancel,
          Real.exp_zero,one_mul]
      change _ ≤ u s ^ 2 / L + z^2*L
      rw [← sub_le_iff_le_add,le_div_iff₀ hp]
      have ht := sq_nonneg (|u s| - z*L)
      rw [sub_sq,sq_abs] at ht
      nlinarith [congrArg (· * L) hz,mul_nonneg (abs_nonneg (f s)) hp.le]
    have hf := hw.mono' hm.aestronglyMeasurable (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs]; exact hb s)
    refine ⟨hf,(integral_mono hf.abs hw hb).trans ?_⟩
    unfold w C
    rw [integral_add (hu.2.1.div_const L) (hi.mul_const L),integral_div,integral_mul_const,
      integral_add_right_eq_self v d,add_mul,one_mul]
    exact add_le_add_left ((div_le_iff₀ hp).mpr (by simpa [sq] using hu.2.2)) _
  refine ⟨(he (K+1) (by linarith)).1,?_⟩
  have ht : Tendsto (fun L : ℝ => C*L) (𝓝[>] K) (𝓝 (C*K)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with L hl
  exact (he L hl).2

end WeightedHeight
end
end Flows.Framework
