module

public import Flows.Anosov.Records.RecordsNestedArc

/-! # Expanding blocks of the flow -/

@[expose] public section
open Set Real Filter
noncomputable section
namespace Flows.Anosov.Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {I : ArcCell} {γ : ℝ → M} {l : ℝ}

/-- Arc coordinate after transport.
Use the length coordinate of the transported arc. -/
def travelled (A : Flow M) (γ : ℝ → M) (a : ℝ) (m : ℕ) :=
  A.arcCoord (A.act m ∘ γ) a

/-- Width after an additional block.
Apply the derivative ratio on a subinterval. -/
theorem width_after (h : A.UnstableSegment γ I.left I.right)
    {Q : ArcCell} (hq : Q.closed ⊆ I.closed) (m k : ℕ) :
    ∃ z ∈ Ioo Q.left Q.right, Q.width (travelled A γ I.left (m+k)) =
      A.un k (A.act m (γ z)) * Q.width (travelled A γ I.left m) := by
  obtain ⟨z,hz,he⟩ := (h.transport m).coord_ratio k
    (hq (left_mem_Icc.mpr Q.lt.le)) (hq (right_mem_Icc.mpr Q.lt.le)) Q.lt
  have hcomp : A.act k ∘ (A.act m ∘ γ) = A.act (↑(m+k:ℕ)) ∘ γ := by
    funext x
    simp only [Function.comp_apply,A.add,Nat.cast_add,add_comm (k:ℝ)]
  rw [hcomp] at he
  exact ⟨z,hz,he⟩

/-- Expanding block.
Choose one common duration using hyperbolicity. -/
theorem expanding_block (A : Flow M) :
    ∃ K : ℕ, 0 < K ∧ ∀ p, 2 < A.un K p := by
  obtain ⟨_,c,a,_,_,hc,ha,_,hr⟩ := A.strong_rates
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have hh := ((tendsto_exp_atTop.comp ht).const_mul_atTop hc).eventually
    (eventually_gt_atTop 2)
  obtain ⟨K,hK,h'⟩ := ((eventually_gt_atTop (0:ℕ)).and hh).exists
  exact ⟨K,hK,fun p => lt_of_lt_of_le h' (hr K p).1⟩

/-- Flow partitions.
Apply the partition construction to transported arc lengths. -/
theorem flow_partitions (A : Flow M) :
    ∃ K : ℕ, 0 < K ∧ (∀ p, 2 < A.un K p) ∧
      ∀ (I : ArcCell) (γ : ℝ → M), A.UnstableSegment γ I.left I.right →
      ∀ l : ℝ, 0 < l → I.width (A.arcCoord γ I.left) ∈ Icc l (2*l) →
      Nonempty (ArcPartitions I (fun n => travelled A γ I.left (K*n)) l) := by
  obtain ⟨K,hK,he⟩ := expanding_block A
  refine ⟨K,hK,he,?_⟩
  intro I γ h l hl hw
  refine arc_partitions hl (fun n => (h.transport (↑(K*n:ℕ))).coord_continuous)
    (fun n => (h.transport (↑(K*n:ℕ))).coord_strict) ?_ ?_
  · have hzero : A.act 0 ∘ γ = γ := funext fun x => A.zero (γ x)
    simpa only [Nat.mul_zero,travelled,Nat.cast_zero,hzero] using hw
  intro n Q hq
  obtain ⟨z,_,hz⟩ := width_after h hq (K*n) K
  rw [Nat.mul_succ,hz]
  have hp : 0 < Q.width (travelled A γ I.left (K*n)) :=
    sub_pos.mpr ((h.transport (↑(K*n:ℕ))).coord_strict
      (hq (left_mem_Icc.mpr Q.lt.le)) (hq (right_mem_Icc.mpr Q.lt.le)) Q.lt)
  exact mul_le_mul_of_nonneg_right (he _).le hp.le

end Flows.Anosov.Records
