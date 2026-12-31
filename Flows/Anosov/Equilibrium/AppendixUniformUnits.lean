module

public import Flows.Anosov.Equilibrium.AppendixUniformLifts
public import Flows.Anosov.Records.RecordsPhaseWidth
public import Flows.Anosov.Passages.PassageHorizontal

/-! # A common length for unit unstable parametrizations -/

@[expose] public section
open Set Filter Metric
noncomputable section
namespace Flows.Anosov.Flow
open Passage Relative Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {a b x y C D t : ℝ}

/-- Length between two labels at a fixed phase.
Bound the label increment by the original arc length and apply the phase multiplier. -/
theorem lifted_length (h : Lifted U x y a b {y} 1) (hab : a < b)
    (hc : 0 < C) (hk : ∀ p ∈ U.outerBox, ∀ q ∈ U.outerBox,
      dist (U.b p).1.1 (U.b q).1.1 ≤ C * dist p q)
    (hd : 0 < D) (ht : ∀ p, D ≤ A.un t p) {u v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v) :
    D * ((v-u)/C) ≤ A.arcCoord (A.act t ∘ arc U x y) a v -
      A.arcCoord (A.act t ∘ arc U x y) a u := by
  have he (z) (hz : z ∈ Icc a b) : (U.b (arc U x y z)).1.1 = z := by
    have hi : ((z,y),arcTime U x y z) ∈ U.b.target :=
      U.outer (h.fits z hz z hz _ h.second _ h.second).1.1
    rw [arc,U.b.right_inv hi]
  have hh := hk _ (h.outer hv) _ (h.outer hu)
  rw [he _ hv,he _ hu,Real.dist_eq,abs_of_pos (sub_pos.mpr huv),dist_comm] at hh
  have hg := reference_segment h hab
  obtain ⟨z,_,hz⟩ := hg.coord_ratio t hu hv huv
  rw [hz]
  exact mul_le_mul (ht _) (((div_le_iff₀' hc).mpr hh).trans (hg.dist_le hu hv huv.le))
    (div_nonneg (sub_nonneg.mpr huv.le) hc.le) (hd.trans_le (ht _)).le

/-- A uniform length in both orientations.
A finite atlas controls both the horizontal room and the cost of restoring the phase. -/
theorem uniform_units (A : Flow M) : ∃ r > 0, A.UnitIntervals r := by
  obtain ⟨_,_,_,_,_,s,hn,hc,_⟩ := Passage.disk_atlas A
  obtain ⟨C,hC,g⟩ := Passage.Box.horizontal s hn
  obtain ⟨d,hd,k⟩ := uniform_lifts hn hc
  obtain ⟨D,hD,f⟩ := phase_lower A 2
  have hc' : 0 < C+1 := by linarith
  obtain ⟨r,hr,hr'⟩ := exists_between (mul_pos hD (div_pos hd hc'))
  refine ⟨r,hr,unit_intervals hr ?_⟩
  intro p
  obtain ⟨U,hu,hp,h⟩ := k p
  let x := (U.b p).1.1
  let y := (U.b p).1.2
  let t := (U.b p).2
  change Lifted U x y (x-d) (x+d) {y} 1 at h
  have hab : x-d < x+d := by linarith
  have ht : |t| ≤ 2 := (U.in_disk (U.inner_outer (U.core_inner hp))).2
  let γ := A.act t ∘ arc U x y
  have hg := (reference_segment h hab).transport t
  have hh {u v : ℝ} := lifted_length (u := u) (v := v) h hab hc' (fun q hq z hz => (g U hu q hq z hz).1.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) dist_nonneg)) hD (f t ht)
  refine ⟨γ,x-d,x,x+d,hg,h.first,?_,?_,?_⟩
  · change A.act t (arc U x y x) = p
    rw [← lifted_arc,lifted_disk]
    exact (U.adapted.2.2.2.1 _ _ (U.b.map_source hp.1)).symm.trans (U.b.left_inv hp.1)
  · have hl := hh (left_mem_Icc.mpr hab.le) h.first (by linarith)
    rw [sub_sub_cancel,show A.arcCoord (A.act t ∘ arc U x y) (x-d) (x-d) = 0 by simp [arcCoord],sub_zero] at hl
    exact hr'.trans_le hl
  have hl := hh h.first (right_mem_Icc.mpr hab.le) (by linarith)
  rw [add_sub_cancel_left] at hl
  exact hr'.trans_le hl

end Flows.Anosov.Flow
