module

public import Flows.Anosov.Passages.TransversePowers
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.Analysis.Convex.Topology

/-! # Absence of atoms on a compact label interval -/

@[expose] public section
open MeasureTheory Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Transverse
variable {I : Set ℝ} {ν : Measure ℝ}

/-- Small mass of small intervals.
Use the upper power estimate uniformly up to the endpoints. -/
theorem small_balls (h : IntervalBounds ν I) (hI : IsCompact I)
    (ho : OrdConnected I) (hn : (interior I).Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ x ∈ I, ν.real (ball x r ∩ I) < ε := by
  obtain ⟨_,η,_,C,_,hη,_,hC,h⟩ := h
  have hw := length_pos hn hI.bddBelow hI.bddAbove
  have hp := (h I I ho ho (Subset.rfl) (Subset.rfl) hn).1
  let F := fun r : ℝ => C * (2*r/volume.real I)^η * ν.real I
  have ht : ContinuousAt F 0 := by
    unfold F
    fun_prop (disch := first | positivity | exact Or.inr hη.le)
  have hz : F 0 < ε := by simpa only [F,mul_zero,zero_div,Real.zero_rpow hη.ne',zero_mul] using he
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp (ht.eventually (gt_mem_nhds hz))
  let r := a/2
  have hr : 0 < r := half_pos ha
  have hb : F r < ε := hs (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr]; exact half_lt_self ha)
  refine ⟨r,hr,?_⟩
  intro x hx
  have hcl : x ∈ closure (interior I) := by
    rw [(convex_iff_ordConnected.mpr ho).closure_interior_eq_closure_of_nonempty_interior hn]
    exact subset_closure hx
  have hi : (interior (ball x r ∩ I)).Nonempty := by
    rw [interior_inter,isOpen_ball.interior_eq]
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hcl r hr
    exact ⟨y,mem_ball.mpr (by rwa [dist_comm]),hy⟩
  have hl := (h _ I ((convex_ball x r).ordConnected.inter ho) ho inter_subset_right
    (Subset.rfl) hi).2.2
  have hm : volume.real (ball x r ∩ I) ≤ 2*r := by
    rw [← volume_real_ball (a := x) hr.le]
    exact measureReal_mono inter_subset_left measure_ball_lt_top.ne
  exact ((div_le_iff₀ hp).mp hl).trans_lt ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right hm hw.le) hη.le) hC.le) hp.le).trans_lt hb)

/-- Absence of atoms.
Compare the mass of an atom with the uniform bounds at a point of its support. -/
theorem no_atoms [IsFiniteMeasure ν] (h : IntervalBounds ν I) (hI : IsCompact I)
    (ho : OrdConnected I) (hn : (interior I).Nonempty) : NoAtoms (ν.restrict I) := by
  let μ := ν.restrict I
  constructor
  intro S hs
  have he : 0 < μ.real S := ENNReal.toReal_pos hs.pos.ne' (measure_ne_top _ _)
  have hm : μ.restrict S ≠ 0 := by
    intro hz
    have hh := congrArg (fun m : Measure ℝ => m univ) hz
    exact hs.pos.ne' (by simpa only [Measure.restrict_apply_univ,FunLike.coe_zero,Pi.zero_apply] using hh)
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (mt Measure.support_eq_empty_iff.mp hm)
  have hi : x ∈ I := by
    have hx' : x ∈ μ.support := (Measure.support_restrict_subset hx).2
    exact hI.isClosed.closure_eq ▸ (Measure.support_restrict_subset hx').1
  obtain ⟨r,hr,hb⟩ := small_balls h hI ho hn he
  have hp := (Measure.mem_support_iff_forall _).mp hx _ (ball_mem_nhds x hr)
  rw [Measure.restrict_apply isOpen_ball.measurableSet] at hp
  have hh : μ (ball x r ∩ S) = μ S :=
    (hs.measure_eq_zero_or_eq inter_subset_right).resolve_left hp.ne'
  have hl : μ.real S ≤ μ.real (ball x r) :=
    (congrArg ENNReal.toReal hh.symm).trans_le (measureReal_mono inter_subset_left)
  change μ.real S ≤ (ν.restrict I (ball x r)).toReal at hl
  rw [Measure.restrict_apply isOpen_ball.measurableSet] at hl
  exact (hb x hi).not_ge hl

end Flows.Anosov.Transverse
