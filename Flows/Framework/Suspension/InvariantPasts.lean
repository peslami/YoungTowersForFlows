module

public import ErgodicTheory.NaturalExtension.NaturalExtension

/-! # Uniqueness of the invariant measure on the space of pasts

Pulling a cylinder back by the forward return removes the most
recent symbol and restricts the future. Induction therefore recovers
all joint cylinder masses from the future marginal alone.
-/

@[expose] public section
open MeasureTheory Set Filter Function PiNat
namespace Flows.Framework.Past
variable {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {F : X → X} {l : X → ι} {m v : Measure (X × (ℕ → ι))}

/-- Removing the most recent label. Read the first
symbol from the current future. -/
theorem cylinder_return (hm : MeasurePreserving (forward F l) m m)
    {s : Set X} (hs : MeasurableSet s) (u : ℕ → ι) (n : ℕ) :
    m (s ×ˢ cylinder u (n+1)) =
      m ((F ⁻¹' s ∩ l ⁻¹' {u 0}) ×ˢ cylinder (tail u) n) := by
  rw [← hm.measure_preimage (hs.prod (measurable_cylinder u (n+1))).nullMeasurableSet]
  congr 1
  ext p
  constructor
  · rintro ⟨h,hc⟩
    exact ⟨⟨h,hc 0 (Nat.succ_pos _)⟩,fun j hj => hc (j+1) (Nat.succ_lt_succ hj)⟩
  · rintro ⟨⟨h,hl⟩,hc⟩
    refine ⟨h,?_⟩
    rintro (_ | j) hj
    · exact hl
    · exact hc j (Nat.lt_of_succ_lt_succ hj)

/-- Agreement on future sets and past cylinders.
Iterate the reduction to a set of futures. -/
theorem cylinder_agreement (hm : MeasurePreserving (forward F l) m m)
    (hv : MeasurePreserving (forward F l) v v) (he : m.fst = v.fst)
    (hf : Measurable F) (hl : Measurable l)
    {s : Set X} (hs : MeasurableSet s) (u : ℕ → ι) (n : ℕ) :
    m (s ×ˢ cylinder u n) = v (s ×ˢ cylinder u n) := by
  induction n generalizing s u with
  | zero =>
    rw [cylinder_zero,prod_univ,← Measure.fst_apply hs,he,Measure.fst_apply hs]
  | succ n ih =>
    rw [cylinder_return hm hs,cylinder_return hv hs]
    exact ih ((hf hs).inter (hl (measurableSet_singleton _))) _

/-- Invariant pasts are unique. Compare the past
marginals after restricting both measures to the same future set. -/
theorem invariant_unique [Countable ι] [Nonempty ι] [IsFiniteMeasure m]
    (hm : MeasurePreserving (forward F l) m m)
    (hv : MeasurePreserving (forward F l) v v) (he : m.fst = v.fst)
    (hf : Measurable F) (hl : Measurable l) : m = v := by
  apply Measure.ext_prod
  intro s t hs ht
  have ha (w : Measure (X × (ℕ → ι))) (a : Set (ℕ → ι)) (ha : MeasurableSet a) :
      (w.restrict (Prod.fst ⁻¹' s)).snd a = w (s ×ˢ a) := by
    rw [Measure.snd_apply ha,Measure.restrict_apply (measurable_snd ha),inter_comm]
    rfl
  have hu : (m.restrict (Prod.fst ⁻¹' s)).snd = (v.restrict (Prod.fst ⁻¹' s)).snd := by
    apply measure_ext
    intro u n
    rw [ha m _ (measurable_cylinder u n),ha v _ (measurable_cylinder u n)]
    exact cylinder_agreement hm hv he hf hl hs u n
  rw [← ha m t ht,← ha v t ht,hu]

end Flows.Framework.Past
