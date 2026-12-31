module

public import Flows.Anosov.Visits.VisitsTerminalPatches
public import Flows.Anosov.Passages.TransverseIntervals

/-! # Lower bounds for terminal masses -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} (R : Heights A b)

variable {ν σ : Measure ℝ} {I : Set ℝ} {l c k : ℝ}

/-- Unstable mass.
Use the interior interval in the assigned labels. -/
theorem terminal_mass [IsFiniteMeasure ν] (h : IntervalBounds ν I)
    (hi : IsCompact I) (ho : OrdConnected I) (hn : (interior I).Nonempty) (hl : 0 < l) :
    ∃ k > 0, ∀ Q ⊆ I, ∀ a b : ℝ, Ioo a b ⊆ Q → l ≤ b-a → k ≤ ν.real Q := by
  obtain ⟨A,_,c,_,hA,_,hc,_,g⟩ := h
  have hw := length_pos hn hi.bddBelow hi.bddAbove
  have hp := (g I I ho ho Subset.rfl Subset.rfl hn).1
  refine ⟨c * (l / volume.real I)^A * ν.real I,by positivity,?_⟩
  intro Q hq a b hab h'
  have h₀ : a < b := sub_pos.mp (hl.trans_le h')
  have hn' : (interior (Ioo a b)).Nonempty := by
    rw [isOpen_Ioo.interior_eq]
    exact nonempty_Ioo.mpr h₀
  have H := (g _ I ordConnected_Ioo ho (hab.trans hq) Subset.rfl hn').2.1
  rw [Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr h₀.le)] at H
  apply le_trans _ (measureReal_mono hab)
  apply (le_div_iff₀ hp).mp
  exact le_trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right h' hw.le) (zero_le_one.trans hA))
    hc.le) H

/-- Stable mass.
Include terminal points at the boundary of the stable labels. -/
theorem patch_stable (P : Patch R) (h : IntervalBounds σ R.J)
    (hn : (interior R.J).Nonempty) :
    0 < σ.real (ball P.center.1.2 P.r ∩ R.J) := by
  have hcl : P.center.1.2 ∈ closure (interior R.J) := by
    rw [(convex_iff_ordConnected.mpr R.second).closure_interior_eq_closure_of_nonempty_interior hn]
    exact subset_closure P.labels.2
  have hi : (interior (ball P.center.1.2 P.r ∩ R.J)).Nonempty := by
    rw [interior_inter,isOpen_ball.interior_eq]
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hcl P.r P.pos
    exact ⟨y,mem_ball.mpr (by rwa [dist_comm]),hy⟩
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := h
  exact (g _ _ ((convex_ball _ _).ordConnected.inter R.second) R.second inter_subset_right
    Subset.rfl hi).1

variable [MeasurableSpace M]

/-- Uniform bound for a terminal neighborhood.
Combine the two transverse lower bounds with the time interval. -/
theorem patch_family (μ : Measure M) (ν : Measure ℝ) (P : Patch R)
    (h : IntervalBounds σ R.J) (hn : (interior R.J).Nonempty) (hc : 0 < c) (hk : 0 < k) :
    ∃ L > 0, ∀ Q ⊆ R.I, MeasurableSet Q → k ≤ ν.real Q →
      ∀ y ∈ R.J, ∀ t : ℝ, (∀ x ∈ Q, ((x,y),t) ∈ ball P.center P.r) → Q.Nonempty →
      Family μ R P.N ν σ c L (arcMeasure ν Q (fun x => strong R ((x,y),t))) := by
  let V := ball P.center.1.2 P.r ∩ R.J
  let T := ball P.center.2 P.r
  have hv : 0 < σ.real V := patch_stable R P h hn
  have ht : 0 < volume.real T := by
    rw [show T = ball P.center.2 P.r from rfl,volume_real_ball P.pos.le]
    exact mul_pos (by norm_num) P.pos
  refine ⟨c*k*σ.real V*volume.real T,by positivity,?_⟩
  intro Q hi hm hq y hy t hw he
  obtain ⟨a,ha⟩ := he
  have hb (x) (hx : x ∈ Q) :
      (dist x P.center.1.1 < P.r ∧ dist y P.center.1.2 < P.r) ∧ dist t P.center.2 < P.r := by
    simpa only [mem_ball,Prod.dist_eq,max_lt_iff] using hw x hx
  have hu (x) (hx : x ∈ Q) (v) (hv : v ∈ V) : (x,v) ∈ ball P.center.1 P.r := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (hb x hx).1.1 hv.1
  refine Or.inr ⟨Q,hi,V,inter_subset_right,T,hm,isOpen_ball.measurableSet.inter
    R.second.measurableSet,isOpen_ball.measurableSet,?_,?_,?_,y,⟨(hb _ ha).1.2,hy⟩,t,(hb _ ha).2,rfl⟩
  · rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hc.le]
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl
      ((ENNReal.ofReal_le_ofReal hq).trans ENNReal.ofReal_toReal_le)) ENNReal.ofReal_toReal_le)
      ENNReal.ofReal_toReal_le
  · rintro ⟨x,v⟩ ⟨hx,hv⟩
    exact ball_subset_ball P.small (hu _ hx _ hv)
  rintro ⟨⟨x,v⟩,s⟩ ⟨⟨hx,hv⟩,hs⟩
  apply P.inside _ _ ⟨hi hx,hv.2⟩
  rw [mem_ball,Prod.dist_eq]
  exact max_lt (hu x hx v hv) hs

end Flows.Anosov.Visits
