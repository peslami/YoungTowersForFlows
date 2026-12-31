module

public import Flows.Anosov.Passages.TransverseAtoms

/-! # Power bounds including intervals of length zero -/

@[expose] public section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov
open Transverse

/-- Power estimates for all smaller intervals.
Require nonempty interior only for the denominator interval. -/
def MarginalPowers (ν : Measure ℝ) (I : Set ℝ) : Prop :=
  ∃ A η c C : ℝ, 1 ≤ A ∧ 0 < η ∧ 0 < c ∧ 0 < C ∧
    ∀ D Q : Set ℝ, OrdConnected D → OrdConnected Q → D ⊆ Q → Q ⊆ I →
    (interior Q).Nonempty → 0 < ν.real Q ∧
    c * (volume.real D / volume.real Q) ^ A ≤ ν.real D / ν.real Q ∧
    ν.real D / ν.real Q ≤ C * (volume.real D / volume.real Q) ^ η

/-- Extension to degenerate intervals.
A smaller interval without interior lies in a singleton and has zero mass. -/
theorem IntervalBounds.all_intervals {ν : Measure ℝ} [IsFiniteMeasure ν] {I : Set ℝ}
    (h : IntervalBounds ν I) (hk : IsCompact I) (ho : OrdConnected I)
    (hn : (interior I).Nonempty) : MarginalPowers ν I := by
  have hν := no_atoms h hk ho hn
  obtain ⟨A,η,c,C,hA,hη,hc,hC,h⟩ := h
  refine ⟨A,η,c,C,hA,hη,hc,hC,?_⟩
  intro D Q hD hQ hs ht hq
  refine ⟨(h Q Q hQ hQ Subset.rfl ht hq).1,?_⟩
  by_cases hd : (interior D).Nonempty
  · exact (h D Q hD hQ hs ht hd).2
  have hz : D.Subsingleton := by
    by_contra hh
    obtain ⟨x,hx,y,hy,hxy⟩ := (Set.not_subsingleton_iff.mp hh).exists_lt
    exact hd ((nonempty_Ioo.mpr hxy).mono (interior_maximal
      (Ioo_subset_Icc_self.trans (hD.out hx hy)) isOpen_Ioo))
  have hm : ν.restrict I D = 0 := by
    by_cases he : D.Nonempty
    · obtain ⟨x,hx⟩ := he
      rw [hz.eq_singleton_of_mem hx]
      exact not_ne_iff.mp fun h => hν.not_isAtom _ (Measure.isAtom_singleton_iff.mpr
        (pos_iff_ne_zero.mpr h))
    rw [not_nonempty_iff_eq_empty.mp he,measure_empty]
  rw [Measure.restrict_apply hD.measurableSet,inter_eq_self_of_subset_left (hs.trans ht)] at hm
  simp [Measure.real,hm,hz.measure_zero volume,Real.zero_rpow hη.ne',
    Real.zero_rpow (zero_lt_one.trans_le hA).ne']

end Flows.Anosov
end
