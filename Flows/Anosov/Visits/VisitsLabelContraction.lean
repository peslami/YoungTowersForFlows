module

public import Flows.Anosov.Visits.VisitsExpandedLabels

/-! # Shrinking initial label intervals -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
open Flow Metric
variable {b : Chart M} {r c C : ℝ} {Q : ℕ → Set ℝ}

/-- Reference label.
Read the center of the disk at zero height. -/
theorem disk_reference (R : Heights A b) (h₀ : R.h = 0) :
    R.oU R.a R.d = disk b (R.a,R.d) := by
  simp [Heights.oU,Heights.u,Circulation.Form.unstableOrigin,h₀,A.zero]

/-- Contraction of labels.
Use the terminal length and continuity of the chart at the center. -/
theorem labels_near (R : Heights A b) (h₀ : R.h = 0)
    (hc : 0 < c) (hr : 0 ≤ r)
    (hb : ∀ s, 0 ≤ s → Plante.Contracts A A.unstable (-s) (C*exp (-c*s)))
    (h : ∀ᶠ n in atTop, R.a ∈ Q n ∧
      (∀ x ∈ Q n, ((x,R.d),R.u x R.d) ∈ b.target) ∧
      TerminalArc A (fun x => R.oU x R.d) (Q n) n r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, Q n ⊆ ball R.a ε := by
  have hz := R.target (R.a,R.d) ⟨R.ha,R.hd⟩
  have hm : ContinuousAt (fun p => (b p).1.1) (disk b (R.a,R.d)) :=
    (b.continuousOn.continuousAt (b.open_source.mem_nhds (b.map_target hz))).fst.fst
  obtain ⟨δ,hδ,ht⟩ := Metric.continuousAt_iff.mp hm ε he
  have hl := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hl' := hl.const_mul (C*r)
  rw [mul_zero] at hl'
  filter_upwards [h,hl'.eventually (gt_mem_nhds hδ)] with n hn hd
  intro x hx
  have hh := hn.2.2.back hr hb x hx R.a hn.1 0 ⟨le_rfl,Nat.cast_nonneg _⟩
  rw [A.zero,A.zero,disk_reference R h₀,sub_zero,neg_mul] at hh
  have hw := ht (hh.trans_lt hd)
  have hx' := hn.2.1 x hx
  change dist (b (R.oU x R.d)).1.1 (b (disk b (R.a,R.d))).1.1 < ε at hw
  unfold Heights.oU disk at hw
  rw [← R.adapted.2.2.2.1 _ _ hx',b.right_inv hx',b.right_inv hz] at hw
  exact hw

end Flows.Anosov.Visits
