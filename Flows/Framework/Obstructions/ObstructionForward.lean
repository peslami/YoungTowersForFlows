module

public import Flows.Framework.Obstructions.ObstructionCost
public import Flows.Framework.Obstructions.ObstructionContinuationPhase

/-! # Duality for elapsed times -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    (x₀ : X) (y₀ : Y)


variable {b : Option ℕ → ℝ} {z : ℂ} {n : Option ℕ} {f g : X → ℂ} {D G : ℝ}

/-- Measurable transfer.
There are countably many symbols. -/
theorem measurable_transfer (u : ι → ℂ) (hf : Measurable f) :
    Measurable (transfer T u f) := by
  let _ := T.countable
  exact Measurable.tsum fun i => measurable_const.mul
    ((Complex.continuous_ofReal.measurable.comp (T.strips.measurable i)).mul
      (hf.comp (T.strips.inverse i)))

/-- Measurable numerator.
Every iterate of the centered transfer is measurable. -/
theorem measurable_numerator (u : ι → ℂ) (hf : Measurable f) :
    Measurable (numerator T x₀ u f) := by
  have hs {v : X → ℂ} (hv : Measurable v) : Measurable (series T x₀ u v) := by
    apply Measurable.tsum
    intro n
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (measurable_transfer T u ih).sub measurable_const
  exact (measurable_const.mul (hs hf)).add (measurable_const.mul (hs measurable_const))

/-- Elapsed multiplier. -/
def elapsedPhase (w : ℂ) (k : ℕ) (x : X) := Complex.exp (-w*cost T y₀ k x)

/-- Measurable elapsed multiplier. -/
theorem measurable_elapsedPhase (w : ℂ) (k : ℕ) : Measurable (elapsedPhase T y₀ w k) :=
  (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
    (cost_measurable T y₀ k))).cexp

/-- Modulus of the elapsed multiplier.
On the right the multiplier has norm at most one
at every future with nonnegative corrected time. -/
theorem elapsed_norm (b : Option ℕ → ℝ) (n : Option ℕ) (z : ℂ) (k : ℕ) (x : X) :
    ‖elapsedPhase T y₀ (parameter b n z) k x‖ = Real.exp (-z.re * cost T y₀ k x) := by
  simp [elapsedPhase,parameter,Complex.norm_exp,Complex.mul_re]

/-- The dual identity for a tower.
The terminal function is only required to be bounded
almost everywhere for the future marginal. -/
theorem forward (h : ∀ x z y v, displacement T.B.shift x z y v = 0)
    (hb : Returns (duration T x₀ y₀) b) (n : Option ℕ) (hz : 0 < z.re)
    (hf : Measurable f) (hf' : ∀ x, ‖f x‖ ≤ D)
    (hg : Measurable g) (hg' : ∀ᵐ x ∂T.ν, ‖g x‖ ≤ G) (k : ℕ) :
    (∫ x, f x * elapsedPhase T y₀ (parameter b n z) k x * g (T.F^[k] x) ∂T.ν) =
    ∫ x, (transfer T (wave (duration T x₀ y₀) b n z))^[k] f x * g x ∂T.ν := by
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  let u := wave (duration T x₀ y₀) b n z
  have hu : Size T u 1 :=
    size_of_norm T fun i => by
      rw [wave_norm]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le)
        (T.positive.le.trans (duration_lower T x₀ y₀ h T.lower i)))
  induction k generalizing f with
  | zero => simp [elapsedPhase,cost,elapsed]
  | succ k ih =>
    have hm := T.strips.invariant
    have hi : Integrable (fun x => f x * elapsedPhase T y₀ (parameter b n z) (k+1) x *
        g (T.F^[k+1] x)) T.ν := by
      refine (integrable_const (μ := T.ν) (D * 1 * G)).mono'
        (((hf.mul (measurable_elapsedPhase T y₀ _ _)).mul
          (hg.comp (hm.measurable.iterate _))).aestronglyMeasurable) ?_
      filter_upwards [cost_full T x₀ y₀ h hb,(hm.iterate (k+1)).quasiMeasurePreserving.ae hg']
        with x hx hgx
      simp only [norm_mul,elapsed_norm]
      have ht := T.positive
      have hd := (norm_nonneg _).trans (hf' x)
      exact mul_le_mul (mul_le_mul (hf' _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le)
          ((show 0 ≤ (↑(k+1:ℕ):ℝ)*T.c by positivity).trans (hx _).1)))
        (Real.exp_pos _).le hd) hgx (norm_nonneg _) (by positivity)
    rw [dual T (f := fun x => f x * elapsedPhase T y₀ (parameter b n z) (k+1) x * g (T.F^[k+1] x)) ((hf.mul (measurable_elapsedPhase T y₀ _ _)).mul
      (hg.comp (hm.measurable.iterate _))) hi,iterate_succ_apply,
      ← ih (measurable_transfer T u hf) (fun x => by simpa using (hu.bound hf' x).2)]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    simp only [applyZero,transfer,← tsum_mul_right]
    apply tsum_congr
    intro i
    rw [show k+1 = 1+k by omega,elapsedPhase,cost_add,iterate_one,
      cost_one T x₀ y₀ h i _ (T.strips.inside i x),T.strips.right,add_comm 1 k,iterate_succ_apply,T.strips.right,Complex.ofReal_add,mul_add,Complex.exp_add]
    simp only [u,wave,elapsedPhase]
    ring

end
end Flows.Framework.YoungStructure.Obstruction
