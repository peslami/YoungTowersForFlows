module

public import Flows.Framework.Plaques.UnstableWindow

/-! # Regularity along unstable plaques in the past suspension -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
    {f g : M → ℝ} {a b K L C β δ ζ r : ℝ} {p q : M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past
variable (V : T.Realization)

/-- Preceding unstable return time.
The first symbol gives the strip and the remaining symbols
specify the past at departure. -/
noncomputable def previousTime (y : ℕ → ι) := T.B.timeU (y 0) (V.π (tail y))

/-- Measurability of the preceding time.
Compose the branch times with the symbolic head and tail. -/
theorem measurable_previousTime : Measurable V.previousTime := by
  let _ := T.countable
  let _ := T.symbols
  have h : Measurable fun p : ι × Y => T.B.timeU p.1 p.2 :=
    measurable_from_prod_countable_right T.timeU
  exact h.comp ((measurable_pi_apply 0).prodMk (V.measurable.comp measurable_tail))

/-- For Lemma 10.2. Regularity on unstable plaques.
At almost every symbolic past use one set of bounds for all
futures and intervals. The second integral is over the overlap
where both translated heights belong to the interval. -/
structure UnstableRegular (V : T.Realization) (f : M → ℝ) (K α : ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ p, |f p| ≤ K
  estimates : ∀ᵐ y ∂V.E.m.snd, ∀ (x z : X) (I : Set ℝ), OrdConnected I →
    I ⊆ Ioo (-V.previousTime y) 0 → (∃ a, I ⊆ Icc a (a+1)) →
    (∫ v in I, |f (ψ.act v (T.u (x,V.π y))) - f (ψ.act v (T.u (z,V.π y)))|^2) ≤
      K^2 * dist x z ^ (2*α) ∧
    ∀ b : ℝ, |b| ≤ 1 →
      (∫ v in I ∩ {v | v+b ∈ I},
        |f (ψ.act (v+b) (T.u (x,V.π y))) - f (ψ.act v (T.u (x,V.π y)))|^2) ≤
          K^2 * |b| ^ (2*α)

/-- Lemma 10.2 (Hölder regularity assertion). The bound holds
on every negative unit window and hence on the specified
intervals for every symbolic past. -/
theorem unstable_of_holder (hf : HolderControl f β K) (hb : 0 < β) (hb' : β ≤ 1) :
    V.UnstableRegular f (4*T.C*K) (T.ζ*β/2) := by
  let _ := T.phase_borel
  refine ⟨(hf.continuous hb).measurable,fun p => ?_,Eventually.of_forall ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hf.bound p).trans (le_mul_of_one_le_left hf.nonneg (by linarith [T.constant]))
  · rintro y x z I _ hn ⟨a,hi⟩
    exact ⟨T.unstable_window hf hb hb' x z _ (fun _ hv => (hn hv).2) hi,
      fun b hs => T.translation_window hf hb hb' x _ (inter_subset_left.trans hi) hs⟩

end Realization
end YoungStructure
end Flows.Framework
