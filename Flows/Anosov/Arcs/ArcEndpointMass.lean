module

public import Flows.Anosov.Arcs.ArcCutoff

/-! # Mass near the endpoints of an interval -/

@[expose] public section
open Flows.Framework
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Arcs
variable {a b δ η H : ℝ} {D I : Set ℝ} {ν : Measure ℝ}

/-- The normalized upper interval estimate gives one
power bound for all subintervals of a prescribed maximum width. -/
theorem small_mass (hi : OrdConnected I) (hm : ν I = 1) (h : IntervalBounds ν I) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
      ∀ a b δ : ℝ, a < b → Icc a b ⊆ I → b-a ≤ δ →
        ν.real (Icc a b) ≤ C * δ ^ η := by
  obtain ⟨A,η,c,C,_,hη,_,hC,h⟩ := h
  refine ⟨η,C * (volume.real I)⁻¹ ^ η,hη,by positivity,?_⟩
  intro a b δ hab hs hd
  have hu := (h _ I ordConnected_Icc hi hs (Subset.refl I)
    (by rw [interior_Icc]; exact nonempty_Ioo.mpr hab)).2.2
  have he : ν.real I = 1 := by simp [Measure.real,hm]
  rw [he,div_one,Real.volume_real_Icc_of_le hab.le] at hu
  refine hu.trans ?_
  have hl := (sub_pos.mpr hab).le
  rw [div_eq_inv_mul,Real.mul_rpow (by positivity) hl,mul_assoc]
  gcongr

/-- The error is supported on the union of the two
endpoint intervals. Their overlap causes no loss of uniformity. -/
theorem taper_error [IsFiniteMeasure ν] (hd : 0 < δ)
    (ho : OrdConnected D) (hl : Ioo a b ⊆ D) (hu : D ⊆ Icc a b)
    {f : ℝ → ℝ} (hf : Integrable f ν) (hH : ∀ x, |f x| ≤ H) :
    |(∫ x in D, f x ∂ν) - ∫ x, taper a b δ x * f x ∂ν| ≤
      (ν.real (Icc a (min b (a+δ))) + ν.real (Icc (max a (b-δ)) b)) * H := by
  let E := Icc a (min b (a+δ)) ∪ Icc (max a (b-δ)) b
  have he : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  have hn := (abs_nonneg _).trans (hH 0)
  obtain ⟨hs,hb,hg⟩ := taper_bounds hd a b
  have hi := hf.bdd_mul (hg.continuous zero_lt_one).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)
  have hD := ho.measurableSet
  have ht := (integrable_const (μ := ν) H).indicator he
  rw [← integral_indicator hD,← integral_sub (hf.indicator hD) hi,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono ((hf.indicator hD).sub hi).norm ht ?_).trans ?_)
  · intro x
    change ‖D.indicator f x - taper a b δ x * f x‖ ≤ E.indicator (fun _ => H) x
    have hp : 0 ≤ E.indicator (fun _ => H) x := indicator_nonneg (fun _ _ => hn) _
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx,← one_sub_mul,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (hb x).2)]
      by_cases hx' : x ∈ E
      · rw [indicator_of_mem hx']
        exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hb x).1)).trans (hH x)
      obtain ⟨hx₁,hx₂⟩ := hu hx
      have h₁ : a+δ ≤ x := le_of_not_gt (fun h => hx' (.inl ⟨hx₁,le_min hx₂ h.le⟩))
      have h₂ : x ≤ b-δ := le_of_not_gt (fun h => hx' (.inr ⟨max_le hx₁ h.le,hx₂⟩))
      rwa [taper_eq hd h₁ h₂,sub_self,zero_mul]
    have hz : taper a b δ x = 0 := by
      by_contra h
      exact hx (hl (hs h))
    rwa [indicator_of_notMem hx,hz,zero_mul,sub_zero,norm_zero]
  rw [integral_indicator_const _ he,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (measureReal_union_le _ _) hn

end Flows.Anosov.Arcs
