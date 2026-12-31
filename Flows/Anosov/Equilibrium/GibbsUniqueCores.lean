module

public import Flows.Anosov.Equilibrium.GibbsUniqueEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Measure.Regular

/-! # Compact cores of arbitrary finite Borel partitions -/

@[expose] public section
open Set Metric Filter Real MeasureTheory Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ ν : Measure M} {ε : ℝ}

omit [MetricSpace M] [BorelSpace M] in
/-- An exceptional label.
If all labels except the first have small mass, the entropy is small. -/
theorem small_label_cost [IsFiniteMeasure ν] (hn : ν univ = 1) (k : ℕ)
    (he : 0 < ε) :
    ∃ δ > 0, ∀ g : M → Fin (k+1), Measurable g →
      (∀ i : Fin k, Cells.mass ν g i.succ < δ) → Cells.H ν g ≤ ε := by
  let b := ε/((k:ℝ)+1)
  have hb : 0 < b := by unfold b; positivity
  have hc : Continuous (fun x : ℝ => negMulLog x + x) := continuous_negMulLog.add continuous_id
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt
    (gt_mem_nhds (show negMulLog 0 + 0 < b by simpa using hb)))
  refine ⟨δ,hδ,?_⟩
  intro g hg hm
  have hu := Cells.total (μ := ν) hg
  rw [Fin.sum_univ_succ,measureReal_def,hn,ENNReal.toReal_one] at hu
  have hl : ∑ i : Fin k, (negMulLog (Cells.mass ν g i.succ) + Cells.mass ν g i.succ) ≤
      ∑ _ : Fin k, b := by
    refine Finset.sum_le_sum fun i _ => le_of_lt (h (a := Cells.mass ν g i.succ) ?_)
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ Cells.mass ν g i.succ from measureReal_nonneg)]
    exact hm i
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  have hx := negMulLog_le_one_sub_self (show 0 ≤ Cells.mass ν g 0 from measureReal_nonneg)
  have he' : (k:ℝ)*b ≤ ε := by
    unfold b
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  change (∑ i, negMulLog (Cells.mass ν g i)) ≤ _
  rw [Fin.sum_univ_succ]
  linarith only [hx,hu,hl,he']

omit [MeasurableSpace M] [BorelSpace M] in
/-- Separation of finitely many compact cores.
The common radius applies to every pair of distinct labels. -/
theorem separated_cores {k : ℕ} (f : M → Fin k) (K : Fin k → Set M)
    (hk : ∀ i, IsCompact (K i)) (hs : ∀ i, K i ⊆ f ⁻¹' {i}) :
    ∃ r > 0, ∀ x y, x ∈ K (f x) → y ∈ K (f y) → dist x y < r → f x = f y := by
  have h : ∀ i j : Fin k, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ x ∈ K i, ∀ y ∈ K j, dist x y < r → i = j := by
    intro i j
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ _ _ _ _ => he
    have hd : K i ⊆ (K j)ᶜ := fun x hx hy =>
      he ((show f x = i from hs i hx).symm.trans (hs j hy))
    obtain ⟨d,hp,hb⟩ := (hk i).exists_thickening_subset_open (hk j).isClosed.isOpen_compl hd
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with r hr
    intro x hx y hy hxy
    exact (hb (mem_thickening_iff.mpr ⟨x,hx,(dist_comm y x).trans_lt (hxy.trans hr)⟩) hy).elim
  obtain ⟨r,hr,hu⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (eventually_all.mpr fun i => eventually_all.mpr (h i))).exists
  exact ⟨r,hr,fun x y hx hy => hu _ _ x hx y hy⟩

/-- An auxiliary partition of small entropy.
On compact parts of the original cells the extra code is zero.
Elsewhere it records the original label. -/
theorem Partition.auxiliary [CompactSpace M] [IsFiniteMeasure ν] (q : Partition M)
    (hn : ν univ = 1) (he : 0 < ε) :
    ∃ (b : Partition M) (r : ℝ), 0 < r ∧ Cells.H ν b.code ≤ ε ∧
      ∀ x y, b.code x = b.code y → dist x y < r → q.code x = q.code y := by
  classical
  obtain ⟨δ,hd,h⟩ := small_label_cost hn q.k he
  choose K hs hk hm using fun i : Fin q.k =>
    (q.measurable (measurableSet_singleton i)).exists_isCompact_sdiff_lt (measure_ne_top ν _)
      (ENNReal.ofReal_pos.mpr hd).ne'
  obtain ⟨r,hr,hk'⟩ := separated_cores q.code K hk hs
  let S := ⋃ i, K i
  have hS : MeasurableSet S := MeasurableSet.iUnion fun i => (hk i).measurableSet
  have hin (x) (hx : x ∈ S) : x ∈ K (q.code x) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [show q.code x = i from hs i hi]
    exact hi
  let g := fun x => if x ∈ S then (0:Fin (q.k+1)) else (q.code x).succ
  have hg : Measurable g := Measurable.ite hS measurable_const
    ((measurable_of_finite Fin.succ).comp q.measurable)
  refine ⟨⟨_,g,hg⟩,r,hr,h g hg ?_,?_⟩
  · intro i
    have hp : g ⁻¹' {i.succ} ⊆ (q.code ⁻¹' {i}) \ K i := by
      intro x hx
      by_cases hx' : x ∈ S
      · simp [g,hx',eq_comm] at hx
      exact ⟨by simpa [g,hx'] using hx,fun hu => hx' (mem_iUnion.mpr ⟨i,hu⟩)⟩
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp
      ((measure_mono hp).trans_lt (hm i))
  intro x y hxy ht
  change g x = g y at hxy
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · exact hk' x y (hin x hx) (hin y hy) ht
  · exact (Fin.succ_ne_zero (q.code y) (by simpa [g,hx,hy] using hxy.symm)).elim
  · simp [g,hx,hy] at hxy
  simpa [g,hx,hy] using hxy

end Flows.Anosov.Flow
