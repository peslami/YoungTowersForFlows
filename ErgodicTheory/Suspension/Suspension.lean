module

public import ErgodicTheory.Suspension.Reduction

/-! # Suspension flow in real time

The tower measure is a measure on the ambient product, concentrated on
the region under the roof. We extend the action by the identity on its
complement. Inside the tower each translation is followed by reduction.
-/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped Classical
namespace Flows.Framework.Tower.Suspension
variable {P : Type*} [MeasurableSpace P] (D : Suspension P)

/-- Time map. Outside the tower the point
stays fixed. -/
noncomputable def advance (t : ℝ) (x : P × ℝ) : P × ℝ :=
  if x ∈ region D.r then D.reduce (move t x) else x

/-- Joint measurability. The region test uses the
initial point. -/
theorem measurable_advance : Measurable (uncurry D.advance) := by
  have hm : Measurable fun p : ℝ × (P × ℝ) => move p.1 p.2 :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).add measurable_fst)
  exact Measurable.ite (measurable_snd (measurable_region D.measurable))
    (D.measurable_reduce.comp hm) measurable_snd

/-- Zero time. The initial height is already reduced. -/
theorem advance_zero (x : P × ℝ) : D.advance 0 x = x := by
  by_cases h : x ∈ region D.r
  · simp [advance, h, move, D.reduce_of_mem h]
  · simp [advance, h]

/-- Addition of times. The first reduction leaves
the orbit unchanged after the second translation. -/
theorem advance_add (t s : ℝ) (x : P × ℝ) :
    D.advance (t + s) x = D.advance t (D.advance s x) := by
  by_cases h : x ∈ region D.r
  · have he : move (t+s) x = move t (move s x) := by simp [move, add_assoc, add_comm t s]
    simp only [advance, h, D.reduce_mem, ite_true, he]
    exact ((D.same_reduce (move s x)).translate t).reduce_eq
  · simp [advance, h]

/-- Suspension flow. Time ranges over all real
numbers and addition of times holds everywhere. -/
noncomputable def flow : BorelFlow (P × ℝ) where
  act := D.advance
  measurable := D.measurable_advance
  zero := D.advance_zero
  add := D.advance_add

/-- Invariant region. For any time, the resulting
point lies in the half-open tower whenever the initial point does. -/
theorem advance_mem {x : P × ℝ} (hx : x ∈ region D.r) (t : ℝ) :
    D.advance t x ∈ region D.r := by
  rw [advance, ite_eq_left hx]
  exact D.reduce_mem _

/-- Orbit from the section. Advancing a representative
agrees with reducing the translated unreduced coordinate. -/
theorem advance_reduce (p : P) (t s : ℝ) :
    D.reduce (p,t+s) = D.flow.act t (D.reduce (p,s)) := by
  change _ = D.advance t _
  rw [advance, ite_eq_left (D.reduce_mem _), add_comm t s]
  exact ((D.same_reduce (p,s)).translate t).reduce_eq

/-- One roof crossing. This equality includes all
positive and negative offsets from the return. -/
theorem reduce_return (p : P) (s : ℝ) :
    D.reduce (p,D.r p+s) = D.reduce (D.R p,s) := by
  apply Same.reduce_eq
  refine ⟨1,0,?_⟩
  change (D.R p,D.r p+s-D.r p) = (D.R p,s)
  rw [add_sub_cancel_left]

/-- Projection by reduction. Since the tower measure
is carried by the region, reduction preserves it. -/
theorem map_reduce (m : Measure P) :
    (lift m D.r).map D.reduce = lift m D.r := by
  have h : D.reduce =ᵐ[(m.prod volume).restrict (region D.r)] id :=
    (ae_restrict_mem (measurable_region D.measurable)).mono fun _ hx => D.reduce_of_mem hx
  rw [lift, Measure.map_smul _ D.measurable_reduce.aemeasurable, Measure.map_congr h, Measure.map_id]

/-- Invariance of the suspension. Apply the duration
identity to reduction itself as the orbit projection. -/
theorem preserves {m : Measure P} [IsFiniteMeasure m] (hR : MeasurePreserving D.R m m)
    (t : ℝ) : MeasurePreserving (D.flow.act t) (lift m D.r) (lift m D.r) := by
  have h := invariant (ψ := D.flow) (o := fun p s => D.reduce (p,s)) hR D.measurable
    (Eventually.of_forall fun p => D.positive.le.trans (D.lower p)) D.measurable_reduce
    D.advance_reduce (Eventually.of_forall D.reduce_return) t
  change MeasurePreserving _ ((lift m D.r).map D.reduce) ((lift m D.r).map D.reduce) at h
  rwa [D.map_reduce] at h

end Flows.Framework.Tower.Suspension
