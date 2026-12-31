module

public import Flows.Anosov.Visits.VisitsBefore

/-! # Improper integrals and pullbacks -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable {x y : M} {η C ν t D : ℝ}

/-- Vanishing terminal factor.
Use convergence of the series at the chosen point. -/
theorem vanishing_term (hF : Continuous F) (hf : ∀ p, |F p| ≤ B)
    (hx : improper A F x ≠ ∞) :
    Tendsto (fun n : ℕ => exp (total A F n x)) atTop (𝓝 0) := by
  have hn := (abs_nonneg _).trans (hf x)
  have hl := (improper_series A hF hf hn x).1
  have hs : ∑' n : ℕ, ENNReal.ofReal (exp (total A F n x)) ≠ ∞ := by
    intro he
    rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'] at hl
    exact hx (top_unique hl)
  simpa only [ENNReal.toReal_ofReal (exp_pos _).le] using
    (ENNReal.summable_toReal hs).tendsto_atTop_zero

/-- Comparison through the terminal time.
Split the improper integral at the given endpoint. -/
theorem through_time (hF : Continuous F) (ht : 0 ≤ t)
    (h : ∀ u ∈ Icc 0 t, total A F u y - total A F u x ≤ D) :
    improper A F y ≤ ENNReal.ofReal (exp D) *
      (improper A F x + ENNReal.ofReal (exp (total A F t x)) * improper A F (A.act t y)) := by
  have hh (u) (hu : u ∈ Icc 0 t) : ENNReal.ofReal (exp (total A F u y)) ≤
      ENNReal.ofReal (exp D) * ENNReal.ofReal (exp (total A F u x)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (sub_le_iff_le_add.mp (h u hu)))
  rw [improper_split A hF ht y,mul_add,← mul_assoc]
  refine add_le_add ?_ (mul_le_mul_left (hh t ⟨ht,le_rfl⟩) _)
  rw [improper,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (setLIntegral_mono' measurableSet_Ico
    (fun u hu => hh u (Ico_subset_Icc_self hu))).trans
      (lintegral_mono' (Measure.restrict_mono (show Ico (0:ℝ) t ⊆ Ici 0 from fun _ hu => hu.1) le_rfl) (fun _ => le_rfl))

/-- Comparison on a pulled back arc.
Control every initial segment by backward contraction. -/
theorem through_arc (hF : Framework.HolderControl F η B) (he : 0 < η)
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hν : 0 < ν)
    (hd : ∀ s ∈ Icc 0 t, dist (A.act s y) (A.act s x) ≤ C*exp (-ν*(t-s))) :
    improper A F y ≤ ENNReal.ofReal (exp (B*C^η*(ν*η)⁻¹)) *
      (improper A F x + ENNReal.ofReal (exp (total A F t x)) * improper A F (A.act t y)) := by
  refine through_time (hF.continuous he) ht ?_
  intro u hu
  apply le_of_abs_le
  apply Passage.together hF he hu.1 hC hν (Or.inr rfl)
  intro s hs
  refine (hd s ⟨hs.1,hs.2.trans hu.2⟩).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_sub_right hu.2 s) (neg_nonpos.mpr hν.le))

end Flows.Anosov.Visits
