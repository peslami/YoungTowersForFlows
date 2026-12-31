module

public import Flows.Framework.Suspension.GroupedSegments
public import Flows.Framework.NaturalExtension.FlowExtension

/-! # Rectangle formula from the coding measure

The coding map sends the symbolic measure to the rectangle measure.
Only the future coordinate enters the grouped time. Both assertions
are used at the level of integrals.
-/

@[expose] public section
open MeasureTheory Filter Set
namespace Flows.Framework.Tower
variable {X Y M C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] [MeasurableSpace C] {ψ : BorelFlow M}
    {m : Measure (X × Y)} {R : X × Y → X × Y} {F : X → X} {r : X → ℝ}
    {b : X × Y → M} {g : M → ℝ} {L : ℝ} {η : Measure C} {π : C → X × Y}

/-- Future clock. Iterating the return on the
rectangle and summing the future times gives the same clock as
summing along the future map. -/
theorem elapsed_fst (hR : MeasurePreserving R m m)
    (hf : ∀ᵐ p ∂m, (R p).1 = F p.1) (r : X → ℝ) (k : ℕ) :
    ∀ᵐ p ∂m, elapsed R (r ∘ Prod.fst) k p = elapsed F r k p.1 := by
  induction k with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ k ih =>
    filter_upwards [hf,hR.quasiMeasurePreserving.ae ih] with p hp h
    rw [elapsed,elapsed,h,hp]
    rfl

/-- Coding and projection. For a nonnegative
integrable roof, projection through the coding map gives the
rectangle integral with that roof. -/
theorem coded_integral [IsFiniteMeasure η] (hπ : MeasurePreserving π η m)
    (hm : Measurable b) {t : X × Y → ℝ} (ht : Measurable t)
    (hi : Integrable t m) (hp : ∀ᵐ p ∂m, 0 ≤ t p)
    (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) :
    (∫ x, g x ∂(lift η (t ∘ π)).map (fun z => ψ.act z.2 (b (π z.1)))) =
      (∫ p, t p ∂m)⁻¹ * ∫ p, ψ.segment g (b p) (t p) ∂m := by
  have he (u : X × Y → ℝ) (hu : Measurable u) :
      (∫ z, u (π z) ∂η) = ∫ p, u p ∂m := by
    rw [← integral_map hπ.measurable.aemeasurable hu.aestronglyMeasurable,hπ.map_eq]
  refine Eq.trans (SectionMap.projected_integral (ψ := ψ) (ht.comp hπ.measurable) (hm.comp hπ.measurable)
    (hπ.integrable_comp_of_integrable hi) (hπ.quasiMeasurePreserving.ae hp) hg hb) ?_
  exact congrArg₂ (· * ·) (congrArg Inv.inv (he t ht))
    (he _ ((ψ.measurable_segment hg).comp (hm.prodMk ht)))

/-- Rectangle formula for grouped returns. The coding
measure is integrated with the grouped future roof. The resulting
integral uses one signed return and the mean of the future marginal. -/
theorem grouped_rectangle [IsFiniteMeasure η] (hπ : MeasurePreserving π η m)
    (hR : MeasurePreserving R m m) (hf : ∀ᵐ p ∂m, (R p).1 = F p.1)
    (hs : ∀ᵐ p ∂m, ψ.act (r p.1) (b p) = b (R p))
    (hm : Measurable b) (hr : Measurable r) (hi : Integrable r m.fst)
    {k : ℕ} (hk : 0 < k) (hp : ∀ᵐ p ∂m, 0 ≤ elapsed F r k p.1)
    (hg : Measurable g) (hb : ∀ p, |g p| ≤ L) :
    (∫ x, g x ∂(lift η (fun z => elapsed F r k (π z).1)).map
      (fun z => ψ.act z.2 (b (π z.1)))) =
      (∫ x, r x ∂m.fst)⁻¹ * ∫ p, ψ.segment g (b p) (r p.1) ∂m := by
  have hf₀ : MeasurePreserving Prod.fst m m.fst := ⟨measurable_fst,rfl⟩
  have hj := hf₀.integrable_comp_of_integrable hi
  have he := elapsed_fst hR hf r k
  have ht := measurable_elapsed hR.measurable (hr.comp measurable_fst) k
  have hu := elapsed_integrable hR hj k
  have hn : ∀ᵐ p ∂m, 0 ≤ elapsed R (r ∘ Prod.fst) k p :=
    (he.and hp).mono fun _ h => h.1.symm ▸ h.2
  have hw := lift_congr (hπ.quasiMeasurePreserving.ae he :
    elapsed R (r ∘ Prod.fst) k ∘ π =ᵐ[η] fun z => elapsed F r k (π z).1)
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← hw]
  refine Eq.trans (coded_integral (ψ := ψ) hπ hm ht hu hn hg hb) ?_
  rw [integral_elapsed hR hj,
    integral_segment_elapsed (r := r ∘ Prod.fst) hR hs hm hj hg hb,mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ h]
  rw [Measure.fst,integral_map measurable_fst.aemeasurable hr.aestronglyMeasurable]
  rfl

/-- Normalization for signed returns. Strict positivity
of the grouped time suffices for a positive one-step mean and unit
mass in the grouped suspension. -/
theorem grouped_normalization (hπ : MeasurePreserving π η m) (h0 : m univ ≠ 0)
    (hR : MeasurePreserving R m m) (hf : ∀ᵐ p ∂m, (R p).1 = F p.1)
    (hr : Measurable r) (hi : Integrable r m.fst)
    {k : ℕ} (hk : 0 < k) (hp : ∀ᵐ p ∂m, 0 < elapsed F r k p.1) :
    0 < (∫ x, r x ∂m.fst) ∧ (lift η (fun z => elapsed F r k (π z).1)) univ = 1 := by
  have hf₀ : MeasurePreserving Prod.fst m m.fst := ⟨measurable_fst,rfl⟩
  have hj := hf₀.integrable_comp_of_integrable hi
  have he := elapsed_fst hR hf r k
  let t := elapsed R (r ∘ Prod.fst) k
  have ht : Measurable t := measurable_elapsed hR.measurable (hr.comp measurable_fst) k
  have hn : ∀ᵐ p ∂m, 0 < t p := (he.and hp).mono fun _ h => h.2.trans_eq h.1.symm
  have hw : 0 < ∫ p, t p ∂m := by
    rw [integral_pos_iff_support_of_nonneg_ae (hn.mono fun _ h => h.le)
      (elapsed_integrable hR hj k)]
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr h0) (measure_mono_ae
      (hn.mono fun _ h _ => h.ne'))
  constructor
  · unfold t at hw
    rw [integral_elapsed hR hj] at hw
    rw [Measure.fst,integral_map measurable_fst.aemeasurable hr.aestronglyMeasurable]
    exact pos_of_mul_pos_right hw (show (0 : ℝ) < k by exact_mod_cast hk).le
  · have hu : 0 < ∫ z, t (π z) ∂η := by
      rw [← integral_map hπ.measurable.aemeasurable ht.aestronglyMeasurable,hπ.map_eq]
      exact hw
    have hv : ∀ᵐ z ∂η, 0 ≤ t (π z) := hπ.quasiMeasurePreserving.ae (hn.mono fun _ h => h.le)
    rw [integral_eq_lintegral_of_nonneg_ae hv (ht.comp hπ.measurable).aestronglyMeasurable] at hu
    rw [← lift_congr (hπ.quasiMeasurePreserving.ae he :
      t ∘ π =ᵐ[η] fun z => elapsed F r k (π z).1)]
    exact lift_mass η (ht.comp hπ.measurable) (ENNReal.toReal_pos_iff.mp hu).1.ne'
      (ENNReal.toReal_pos_iff.mp hu).2.ne

end Flows.Framework.Tower
