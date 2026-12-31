import Flows.Billiards3D.Rectangles.DensMass

/-! # DensNormalized -/

open MeasureTheory Set Filter Classical
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Density.Prefix.Family
variable {X Y K : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {H : X × Y → ℝ} {r : ℕ → ℝ}
    {P : Prefix X K} {n : ℕ} {x u : X} (F : P.Family μ ν H r)

variable [Countable K] [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ}

/-- The representative preserves both marginal
integrals everywhere. Only a null set of pasts is changed after
passing to the limit. -/
theorem normalized (hμ : μ univ = 1) (hr : ∀ n, 0 ≤ r n)
    (ht : Tendsto r atTop (𝓝 0)) (hH : Measurable H) (hC : 1 ≤ C)
    (hb : ∀ p, C⁻¹ ≤ H p ∧ H p ≤ C)
    (hx : ∀ x, ∫ y, H (x,y) ∂ν = 1) (hy : ∀ y, ∫ x, H (x,y) ∂μ = 1)
    (hf : ∀ᵐ x ∂μ, P.SectionBound μ ν H r x) :
    ∃ G : X × Y → ℝ, Measurable G ∧ (∀ p, C⁻¹ ≤ G p ∧ G p ≤ C) ∧
      G =ᵐ[μ.prod ν] H ∧ (∀ x, ∫ y, G (x,y) ∂ν = 1) ∧
      (∀ y, ∫ x, G (x,y) ∂μ = 1) ∧
      ∀ n x u, P.key n x = P.key n u → ∀ y, |G (x,y)-G (u,y)| ≤ 2*r n := by
  obtain ⟨T⟩ := P.family hμ hf
  have hm := T.measurable hr ht hH
  have he : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, T.version (x,y) = H (x,y) :=
    (Measure.ae_ae_comm (p := fun x y => T.version (x,y) = H (x,y))
      (measurableSet_eq_fun hm hH)).mp (T.equals hr ht)
  let B := {y | ¬ ∀ᵐ x ∂μ, T.version (x,y) = H (x,y)}
  let A := (toMeasurable ν B)ᶜ
  have ha : MeasurableSet A := (measurableSet_toMeasurable _ _).compl
  have hs : ∀ᵐ y ∂ν, y ∈ A := by
    rw [ae_iff]
    simp only [A, mem_compl_iff, not_not]
    change ν (toMeasurable ν B) = 0
    rw [measure_toMeasurable]
    exact ae_iff.mp he
  let G := fun p : X × Y => if p.2 ∈ A then T.version p else 1
  have h₁ := inv_le_one_of_one_le₀ hC
  refine ⟨G,Measurable.ite (measurable_snd ha) hm measurable_const,?_,?_,?_,?_,?_⟩
  · intro p
    unfold G
    split
    · exact T.bounds hr ht h₁ hC hb p
    exact ⟨h₁,hC⟩
  · refine EventuallyEq.trans ?_ (T.product hr ht hH)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with p hp
    exact ite_eq_left hp
  · intro x
    have hh (p) : |H p| ≤ C := by
      rw [abs_of_nonneg ((inv_nonneg.mpr (zero_le_one.trans hC)).trans (hb p).1)]
      exact (hb p).2
    refine (integral_congr_ae ?_).trans (T.mass hr ht hH hh hx x)
    filter_upwards [hs] with y hy'
    exact ite_eq_left hy'
  · intro y
    by_cases h : y ∈ A
    · have h' : ∀ᵐ x ∂μ, T.version (x,y) = H (x,y) :=
        not_not.mp fun hb' => h (subset_toMeasurable ν B (show y ∈ B from hb'))
      refine (integral_congr_ae ?_).trans (hy y)
      filter_upwards [h'] with x hx'
      simpa only [G,ite_eq_left h] using hx'
    simp only [G,ite_eq_right h,integral_const,Measure.real,hμ,ENNReal.toReal_one,one_smul]
  intro n x u hu y
  by_cases h : y ∈ A
  · simpa only [G,ite_eq_left h] using T.modulus hr ht hu y
  simp only [G,ite_eq_right h,sub_self,abs_zero]
  exact mul_nonneg (by norm_num) (hr n)

end Flows.Billiards3D.Section.Density.Prefix.Family
