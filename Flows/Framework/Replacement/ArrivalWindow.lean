module

public import Flows.Framework.Replacement.ArrivalGap
public import Flows.Framework.Cancellation.ShortError

/-! # Height windows depending on the preceding return -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Topology
open NaturalExtension
variable {v : X → ℝ → ℝ} {g : M → ℝ} {L : ℝ}
variable {B γ D : ℝ}
variable {χ : ℝ → ℝ} {K : ℝ}
variable {A c R : ℝ} {U W : X × (ℕ → ι) → ℝ → ℝ}
open Recovery

/-- Pairing on a variable window.
The squared height norm costs at most the window length
times the square of the uniform bound. -/
theorem bounded_window {f h : ℝ → ℝ} {a : ℝ} {N : ℕ} (hm : Measurable f)
    (hb : ∀ s, |f s| ≤ B) (hs : ∀ s, f s ≠ 0 → s ∈ Ico a (a+N))
    (hh : Measurable h) (hi : IntegrableOn (fun s => h s ^ 2) (Ico a (a+N))) :
    (∫ s, f s * h s)^2 ≤ (B^2*N) * ∫ s in Ico a (a+N), h s ^ 2 := by
  let b := a+(N:ℝ)
  have heq : (fun s => f s ^ 2) = (Ico a b).indicator (fun s => f s ^ 2) := by
    funext s
    by_cases hx : s ∈ Ico a b
    · simp [hx]
    simp [hx,show f s = 0 from by_contra (fun hn => hx (hs s hn))]
  have hc : IntegrableOn (fun _ : ℝ => B^2) (Ico a b) :=
    integrableOn_const (by simp [Real.volume_Ico])
  have hd (s) : f s ^ 2 ≤ B^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb s) 2
  have hf : IntegrableOn (fun s => f s ^ 2) (Ico a b) :=
    hc.mono_nonneg (hm.pow_const 2).aestronglyMeasurable.restrict
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hd)
  have hu : (∫ s, f s ^ 2) ≤ B^2*N := by
    rw [heq,integral_indicator measurableSet_Ico]
    refine (integral_mono hf hc hd).trans_eq ?_
    rw [setIntegral_const,Measure.real,Real.volume_Ico]
    simp [b,mul_comm]
  let w := (Ico a b).indicator h
  have he : (fun s => w s ^ 2) = (Ico a b).indicator (fun s => h s ^ 2) := by
    funext s
    by_cases hx : s ∈ Ico a b <;> simp [w,hx]
  have hw : MemLp w 2 volume := by
    apply (memLp_two_iff_integrable_sq (hh.indicator measurableSet_Ico).aestronglyMeasurable).mpr
    rw [he]
    exact hi.integrable_indicator measurableSet_Ico
  have hj := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (heq.symm ▸ hf.integrable_indicator measurableSet_Ico : Integrable (fun s => f s ^ 2))
  have hew : (fun s => f s * h s) = (fun s => f s * w s) := by
    funext s
    by_cases hx : s ∈ Ico a b
    · rw [show w s = h s from indicator_of_mem hx _]
    simp [show f s = 0 from by_contra (fun hn => hx (hs s hn))]
  rw [hew,← sq_abs]
  have ht := (abs_integral_le_integral_abs (f := fun s => f s * w s) (μ := volume)).trans
    (height_product_le hj hw)
  refine (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans ?_
  rw [mul_pow,heightSize,heightSize,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),he,integral_indicator measurableSet_Ico]
  exact mul_le_mul_of_nonneg_right hu (integral_nonneg fun _ => sq_nonneg _)

/-- Averaged square for a fixed past.
The endpoints may depend on the first past, but are held
fixed when integrating over the future and second past. -/
theorem arrival_section (hf : Measurable (uncurry U)) (hb : ∀ p s, |U p s| ≤ B)
    (hg : UnitLip g) (y : ℕ → ι) (t b : ℝ) (N : ℕ)
    (hs : ∀ x s, U (x,y) s ≠ 0 → s ∈ Ico b (b+N)) :
    let W := V.windowError g (V.π y) t b N
    let D := fun x => ∫ z, ∫ s, V.arrivalGap U t g (x,y) z s ∂volume ∂V.E.K x
    Integrable W V.E.m → Integrable (fun x => D x ^ 2) T.ν ∧
      (∫ x, D x ^ 2 ∂T.ν) ≤ (B^2*N) * ∫ p, W p ∂V.E.m := by
  intro W D hi
  let _ := T.phase_borel
  let F := fun p : X × (ℕ → ι) => ∫ s, V.arrivalGap U t g (p.1,y) p.2 s
  have hm : Measurable F := by
    have hf : Measurable (fun z : (X × (ℕ → ι)) × ℝ => V.arrivalGap U t g (z.1.1,y) z.1.2 z.2) := by
      have he (w : (ℕ → ι) → Y) (hw : Measurable w) :
          Measurable (fun z : (X × (ℕ → ι)) × ℝ =>
            g (ψ.act (t+z.2) (T.b (z.1.1,w z.1.2)))) :=
        (hg.control.continuous zero_lt_one).measurable.comp (ψ.measurable.comp
          ((measurable_const.add measurable_snd).prodMk (T.stable_origin.comp
            (measurable_fst.fst.prodMk (hw.comp measurable_fst.snd)))))
      exact (hf.comp
        ((measurable_fst.fst.prodMk (measurable_const (a := y))).prodMk measurable_snd)).mul
          ((he _ (measurable_const (a := V.π y))).sub (he _ V.measurable))
    exact hf.stronglyMeasurable.integral_prod_right'.measurable
  have he (p : X × (ℕ → ι)) : F p ^ 2 ≤ (B^2*N) * W p := by
    obtain ⟨hh,hj⟩ := V.test_square hg (V.π y) t p b (b+N)
    exact bounded_window (Measurable.of_uncurry_left hf) (hb _) (hs p.1) hh hj
  have hj := (hi.const_mul (B^2*N)).mono_nonneg (hm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall he)
  obtain ⟨ha,hb⟩ := V.conditional_square hm hj
  refine ⟨ha,hb.trans ((integral_mono hj (hi.const_mul _) he).trans_eq ?_)⟩
  rw [integral_const_mul]

end
end Flows.Framework.YoungStructure.Realization
