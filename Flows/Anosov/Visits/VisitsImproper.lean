module

public import Flows.Anosov.Visits.VisitsPowers

/-! # The improper exponential integral -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

/-- Integral over future times.
Allow the integral over the entire nonnegative half line to diverge. -/
def improper (A : Flow M) (F : M → ℝ) (x : M) : ℝ≥0∞ :=
  ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (exp (total A F t x))

/-- Unit interval decomposition.
Partition the half line into half-open intervals. -/
theorem split_units (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ici (0:ℝ), f t) =
      ∑' n : ℕ, ∫⁻ t in Ico (n:ℝ) (n+1), f t := by
  let U (n : ℕ) := Ico (n:ℝ) (n+1)
  have he : Ici (0:ℝ) = ⋃ n, U n := by
    ext t
    rw [mem_iUnion]
    exact ⟨fun ht => ⟨⌊t⌋₊,Nat.floor_le ht,Nat.lt_floor_add_one t⟩,
      fun ⟨n,hn⟩ => (Nat.cast_nonneg n).trans hn.1⟩
  rw [he]
  apply lintegral_iUnion (fun _ => measurableSet_Ico)
  intro n m hnm
  apply disjoint_left.mpr
  intro t ht ht'
  rcases hnm.lt_or_gt with hl|hl
  · exact ht.2.not_ge ((show (n:ℝ)+1 ≤ m by exact_mod_cast hl).trans ht'.1)
  exact ht'.2.not_ge ((show (m:ℝ)+1 ≤ n by exact_mod_cast hl).trans ht.1)

/-- Fractional time.
Compare the orbit integral with its value at the preceding integer. -/
theorem fractional (A : Flow M) (hF : Continuous F)
    (hf : ∀ x, |F x| ≤ B) (hb : 0 ≤ B) (x : M) {a t : ℝ} (ht : t ∈ Ico a (a+1)) :
    |total A F t x - total A F a x| ≤ B := by
  have hh := total_bound A hf (t-a) (A.act a x)
  have he := total_add A hF a (t-a) x
  rw [show a+(t-a) = t by ring] at he
  rw [he,add_sub_cancel_left]
  exact hh.trans (mul_le_of_le_one_right hb
    (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]))

/-- Series bound.
Sum the resulting estimates over all unit intervals. -/
theorem improper_series (A : Flow M) (hF : Continuous F)
    (hf : ∀ x, |F x| ≤ B) (hb : 0 ≤ B) (x : M) :
    let S := ∑' n : ℕ, ENNReal.ofReal (exp (total A F n x))
    ENNReal.ofReal (exp (-B)) * S ≤ improper A F x ∧
    improper A F x ≤ ENNReal.ofReal (exp B) * S := by
  have hu (n : ℕ) (u : ℝ) :
      ENNReal.ofReal (exp u) * ENNReal.ofReal (exp (total A F n x)) =
        ∫⁻ _ in Ico (n:ℝ) (n+1), ENNReal.ofReal (exp (u + total A F n x)) := by
    rw [setLIntegral_const,Real.volume_Ico,add_sub_cancel_left,ENNReal.ofReal_one,
      mul_one,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  dsimp only
  rw [improper,split_units,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  constructor
  · apply tsum_le_tsum
    intro n
    dsimp only
    rw [hu]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (le_sub_iff_add_le.mp
      (abs_le.mp (fractional A hF hf hb x ht)).1))
  apply tsum_le_tsum
  intro n
  dsimp only
  rw [hu]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (sub_le_iff_le_add.mp
    (abs_le.mp (fractional A hF hf hb x ht)).2))


end Flows.Anosov.Visits
