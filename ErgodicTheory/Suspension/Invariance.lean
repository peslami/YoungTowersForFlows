module

public import ErgodicTheory.Suspension.BorelFlow
public import ErgodicTheory.Suspension.Roof

/-! # Invariance of the projected tower measure

Compare two subdivisions of each orbit segment and integrate over the
return section. Invariance of the return cancels the two initial
segments, whose common integral is finite.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal

namespace Flows.Framework
variable {P M : Type*} [MeasurableSpace P] [MeasurableSpace M]

namespace BorelFlow

/-- Fixed time. Each time map is measurable. -/
theorem time (ψ : BorelFlow M) (t : ℝ) : Measurable (ψ.act t) :=
  ψ.measurable.comp ((measurable_const (a := t)).prodMk measurable_id)

/-- Negative times. Compose with the opposite time
map to recover the original measure. -/
theorem all_times (ψ : BorelFlow M) {μ : Measure M}
    (h : ∀ t : ℝ, 0 ≤ t → MeasurePreserving (ψ.act t) μ μ) (t : ℝ) :
    MeasurePreserving (ψ.act t) μ μ := by
  rcases le_total 0 t with ht | ht
  · exact h t ht
  refine ⟨ψ.time t, ?_⟩
  have hi : ψ.act t ∘ ψ.act (-t) = id := by
    ext x
    rw [Function.comp_apply, ← ψ.add, add_neg_cancel, ψ.zero, id_eq]
  calc
    _ = (μ.map (ψ.act (-t))).map (ψ.act t) := by rw [(h _ (neg_nonneg.mpr ht)).map_eq]
    _ = μ := by rw [Measure.map_map (ψ.time t) (ψ.time (-t)), hi, Measure.map_id]

end BorelFlow

namespace Tower
variable {o : P → ℝ → M} {m : Measure P} {r : P → ℝ} {R : P → P} {ψ : BorelFlow M}

omit [MeasurableSpace P] in
/-- Balance at one base point. The final segment is
measured starting from the image under the return map. -/
theorem balance (S : Set M) {p : P} (hr : 0 ≤ r p) {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ s, o p (t + s) = ψ.act t (o p s))
    (hb : ∀ s, o p (r p + s) = o (R p) s) :
    duration o S (fun _ => t) p + duration o (ψ.act t ⁻¹' S) r p =
      duration o S (fun _ => t) (R p) + duration o S r p := by
  have h := subdivisions (fun s => S.indicator (fun _ => (1 : ℝ≥0∞)) (o p s)) ht hr
  simp_rw [ha, hb] at h
  rw [add_comm (duration _ _ _ (R p))]
  exact h

omit [MeasurableSpace M] in
/-- Finite initial segment. Cancellation only uses
finiteness for the fixed translation time. -/
theorem finite_duration [IsFiniteMeasure m] (o : P → ℝ → M) (S : Set M) (t : ℝ) :
    (∫⁻ p, duration o S (fun _ => t) p ∂m) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (duration_bound o S t))
  rw [lintegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- Invariance after projection. The return identity
is needed only almost everywhere on the section. -/
theorem invariant [IsFiniteMeasure m] (hR : MeasurePreserving R m m)
    (hr : Measurable r) (h0 : ∀ᵐ p ∂m, 0 ≤ r p)
    (ho : Measurable (Function.uncurry o))
    (ha : ∀ p t s, o p (t + s) = ψ.act t (o p s))
    (hb : ∀ᵐ p ∂m, ∀ s, o p (r p + s) = o (R p) s) (t : ℝ) :
    MeasurePreserving (ψ.act t) ((lift m r).map (Function.uncurry o))
      ((lift m r).map (Function.uncurry o)) := by
  apply ψ.all_times _ t
  intro a hpos
  refine ⟨ψ.time a, Measure.ext fun S hs => ?_⟩
  rw [Measure.map_apply (ψ.time a) hs, projected m hr ho ((ψ.time a) hs), projected m hr ho hs]
  congr 1
  have hm := measurable_duration ho hs (measurable_const (a := a))
  apply (ENNReal.add_right_inj (finite_duration (m := m) o S a)).mp
  conv_rhs => lhs; rw [← hR.lintegral_comp hm]
  rw [← lintegral_add_left hm, ← lintegral_add_right _ (measurable_duration ho hs hr)]
  apply lintegral_congr_ae
  filter_upwards [h0, hb] with p hp he
  exact balance S hp hpos (ha p a) he

end Tower
end Flows.Framework
