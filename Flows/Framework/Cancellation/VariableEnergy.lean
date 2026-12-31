module

public import Flows.Framework.Cancellation.ShiftEnergy

/-! # Variable translations under a dominated image measure -/

@[expose] public section
open MeasureTheory Filter Set Function
open scoped ENNReal
namespace Flows.Framework
noncomputable section
variable {Z P : Type*} [MeasurableSpace Z] [MeasurableSpace P]
    {n : Measure Z} {m : Measure P} {p : Z → P} {Θ : ℝ}
    {F : P → ℝ → ℝ} {b : Z → ℝ} {A K d : ℝ}

/-- Pullback of a nonnegative integral.
An upper bound for the image measure gives the same factor
for each integrable nonnegative test function. -/
theorem dominated_integral (hp : Measurable p) (ht : 0 ≤ Θ)
    (hn : n.map p ≤ ENNReal.ofReal Θ • m) {f : P → ℝ} (hf : Measurable f)
    (hi : Integrable f m) (h : ∀ x, 0 ≤ f x) :
    Integrable (fun z => f (p z)) n ∧ (∫ z, f (p z) ∂n) ≤ Θ * ∫ x, f x ∂m := by
  have hs := hi.smul_measure (ENNReal.ofReal_ne_top (r := Θ))
  have he := integral_mono_measure hn (Eventually.of_forall h) hs
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal ht] at he
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable).mp
    (hs.mono_measure hn),?_⟩
  rwa [← integral_map hp.aemeasurable hf.aestronglyMeasurable]

/-- Integration of a variable shift.
At each starting point compare the variable shift with
positive fixed increments. Integrate those increments over
the same interval for every starting point. -/
theorem variable_energy [SFinite n] (hm : Measurable (uncurry F))
    (hf : ∀ x, HeightBound (F x) K) (hp : Measurable p)
    (hb : Measurable b) (hd : 0 < d) (hs : ∀ z, |b z| ≤ d)
    (hi : ∀ t ∈ Ioc 0 d, Integrable (fun z => shiftEnergy (F (p z)) t) n ∧
      (∫ z, shiftEnergy (F (p z)) t ∂n) ≤ A^2) :
    Integrable (fun z => shiftEnergy (F (p z)) (b z)) n ∧
    (∫ z, shiftEnergy (F (p z)) (b z) ∂n) ≤ 6 * A^2 := by
  let G := fun z t => Real.sqrt (shiftEnergy (F (p z)) t)
  have hw : Measurable (uncurry G) := by
    have he : Measurable (uncurry (fun z : Z × ℝ => F (p z.1))) :=
      hm.comp ((hp.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
    exact (measurable_shiftEnergy he measurable_snd).sqrt
  have hg : ∀ t ∈ Ioc 0 d, Integrable (fun z => G z t ^ 2) n ∧
      (∫ z, G z t ^ 2 ∂n) ≤ A^2 := by
    simpa only [G,Real.sq_sqrt (shiftEnergy_nonneg _ _)] using hi
  obtain ⟨hj,hk,_⟩ := interval_family_square hd hw hg
  simp only [G,Real.sq_sqrt (shiftEnergy_nonneg _ _)] at hj hk
  have hv : Measurable (uncurry (fun z => F (p z))) :=
    hm.comp ((hp.comp measurable_fst).prodMk measurable_snd)
  have he := measurable_shiftEnergy hv hb
  have hl (z : Z) := shiftEnergy_interval (hf (p z))
    (show Measurable (F (p z)) from hm.comp (measurable_const.prodMk measurable_id)) hd (hs z)
  have hu : Integrable (fun z => d * shiftEnergy (F (p z)) (b z)) n :=
    (hj.const_mul 6).mono' (measurable_const.mul he).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg hd.le (shiftEnergy_nonneg _ _))]
      exact hl z)
  have ht := integral_mono hu (hj.const_mul 6) hl
  rw [integral_const_mul,integral_const_mul] at ht
  refine ⟨?_,le_of_mul_le_mul_left (ht.trans (by linarith)) hd⟩
  simpa only [← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul] using hu.const_mul d⁻¹

/-- Small shifts under domination.
The bound for fixed increments uses the image measure.
The variable shift itself may depend on every initial variable. -/
theorem dominated_energy [SFinite n] [SFinite m] (hm : Measurable (uncurry F))
    (hf : ∀ x, HeightBound (F x) K) (hp : Measurable p)
    (ht : 0 ≤ Θ) (hn : n.map p ≤ ENNReal.ofReal Θ • m)
    (hb : Measurable b) (hd : 0 < d) (hs : ∀ z, |b z| ≤ d)
    (hi : ∀ t ∈ Ioc 0 d, Integrable (fun z => (F z.1 z.2 - F z.1 (z.2+t))^2) (m.prod volume) ∧
      (∫ z, (F z.1 z.2 - F z.1 (z.2+t))^2 ∂m.prod volume) ≤ A^2) :
    Integrable (fun z => shiftEnergy (F (p z)) (b z)) n ∧
    (∫ z, shiftEnergy (F (p z)) (b z) ∂n) ≤ 6 * (Real.sqrt Θ * A)^2 := by
  apply variable_energy hm hf hp hb hd hs
  intro t ht'
  obtain ⟨hj,hk⟩ := hi t ht'
  have he : Measurable (fun x => shiftEnergy (F x) t) :=
    measurable_shiftEnergy hm measurable_const
  obtain ⟨hw,hl⟩ := dominated_integral hp ht hn he hj.integral_prod_left
    (fun _ => shiftEnergy_nonneg _ _)
  rw [integral_prod _ hj] at hk
  rw [mul_pow,Real.sq_sqrt ht]
  exact ⟨hw,hl.trans (mul_le_mul_of_nonneg_left hk ht)⟩

/-- Arbitrary shifts under domination.
Two copies of the height norm suffice for increments of
any size, since each height integral is translation invariant. -/
theorem unrestricted_energy [SFinite m] (hm : Measurable (uncurry F))
    (hf : ∀ x, HeightBound (F x) K) (hp : Measurable p)
    (ht : 0 ≤ Θ) (hn : n.map p ≤ ENNReal.ofReal Θ • m)
    (hb : Measurable b) (hi : Integrable (fun z => uncurry F z ^ 2) (m.prod volume))
    (ha : productHeight m F ≤ A) :
    Integrable (fun z => shiftEnergy (F (p z)) (b z)) n ∧
    (∫ z, shiftEnergy (F (p z)) (b z) ∂n) ≤ 4 * Θ * A^2 := by
  let g := fun x => ∫ s, F x s ^ 2
  have hg : Measurable g := (hm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have h0 (x : P) : 0 ≤ g x := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hj,hk⟩ := dominated_integral hp ht hn hg hi.integral_prod_left h0
  have he (z : Z) : shiftEnergy (F (p z)) (b z) ≤ 4 * g (p z) := by
    have hw : HeightBound (F (p z)) (Real.sqrt (g (p z))) :=
      ⟨Real.sqrt_nonneg _,(hf _).2.1,(Real.sq_sqrt (h0 _)).symm.le⟩
    have hl := (hw.energy (hm.comp (measurable_const.prodMk measurable_id)) (b z)).2.2
    rw [mul_pow,Real.sq_sqrt (h0 _)] at hl
    norm_num at hl
    exact hl
  have hv : Measurable (uncurry (fun z => F (p z))) :=
    hm.comp ((hp.comp measurable_fst).prodMk measurable_snd)
  have hu := (hj.const_mul 4).mono' (measurable_shiftEnergy hv hb).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (shiftEnergy_nonneg _ _)]; exact he z)
  refine ⟨hu,(integral_mono hu (hj.const_mul 4) he).trans ?_⟩
  have hq := (Real.sqrt_le_iff.mp ha).2
  rw [integral_prod _ hi] at hq
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left hq ht)) (by norm_num)

end
end Flows.Framework
