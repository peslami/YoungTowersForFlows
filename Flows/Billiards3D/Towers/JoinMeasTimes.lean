import Flows.Billiards3D.Towers.JoinTimes
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Measurability of the two offsets and return times -/

open Set Billiard3D MeasureTheory Filter
noncomputable section
namespace Flows.Billiards3D.Section.Block

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} (A : Block S) (R : Steps S)
    (hm : ∀ j : ℤ, Measurable (fun p => (A.orbitAt p).length j))
include hm

/-- Measurable elapsed time at a variable index. -/
theorem elapsed_meas : Measurable (fun p : (A.I × A.J) × ℕ => (A.orbitAt p.1).elapsed p.2) := by
  apply measurable_from_prod_countable_left
  intro n
  exact Finset.measurable_sum (Finset.range n) (fun i _ => hm (i:ℤ))

/-- Measurability of the two shifts. -/
theorem offsets_meas (v : A.J) (u : A.I) (U : ℝ) :
    Measurable (fun p : A.I × A.J => A.a p.1 v p.2) ∧
    Measurable (fun p : A.I × A.J => A.b p.2 u p.1 - U) := by
  unfold a b Section.forward Section.backward
  constructor
  · apply Measurable.tsum
    intro i
    exact (hm _).sub ((hm _).comp (measurable_fst.prodMk measurable_const))
  apply Measurable.sub_const
  apply Measurable.neg
  apply Measurable.tsum
  intro i
  exact (hm _).sub ((hm _).comp (measurable_const.prodMk measurable_snd))

/-- The stable roof and the unstable roof are measurable. -/
theorem times_meas (v : A.J) (u : A.I) (U : ℝ) :
    Measurable (A.futureTime R v) ∧ Measurable (A.pastTime R u U) := by
  obtain ⟨ha,hb⟩ := A.offsets_meas hm v u U
  constructor
  · have h : Measurable (fun x : A.I => (x,v)) := measurable_id.prodMk measurable_const
    have hn := (A.hit_meas R.next_mass.measurable).comp h
    have hq := (A.revisit_meas R.next_mass.measurable).comp h
    exact Measurable.ite (hn (Set.to_countable (Ici 1)).measurableSet)
      ((((A.elapsed_meas hm).comp (h.prodMk hn)).add (ha.comp hq)).sub (ha.comp h))
      measurable_const
  have h : Measurable (fun y : A.J => (u,y)) := measurable_const.prodMk measurable_id
  have hn := (A.hit_meas R.prev_mass.measurable).comp h
  have hq := (A.revisit_meas R.prev_mass.measurable).comp h
  exact Measurable.ite (hn (Set.to_countable (Ici 1)).measurableSet)
    ((((A.elapsed_meas hm).comp (hq.prodMk hn)).add (hb.comp h)).sub (hb.comp hq))
    measurable_const

end Flows.Billiards3D.Section.Block
