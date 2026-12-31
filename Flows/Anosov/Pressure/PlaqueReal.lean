module

public import Flows.Anosov.Pressure.PlaqueRepeated

/-! # Extending the upper bound to real durations -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

/-- Persistence of separation.
Later times only increase the intrinsic distance. -/
theorem SeparatedAt.later {F : Finset ℝ} (h : D.SeparatedAt s ρ F) (ha : 0 < a)
    (hst : s ≤ t) : D.SeparatedAt t ρ F := by
  intro x hx y hy hxy
  have he : exp (-a*(t-s)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sub_nonneg.mpr hst))
  exact (h x hx y hy hxy).trans_le ((D.contract s t hst x y).trans
    (mul_le_of_le_one_left (dist_nonneg.trans (D.ambient t x y)) he))

/-- Upper bound at all real times.
Extend each orbit segment to the next strictly larger integer. The extra
cost is bounded independently of the original duration. -/
theorem packing_real (hu : ∀ D ∈ C, D.UnitLine) (ha : 0 < a)
    (hf : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hb : ∀ n : ℕ, 0 < n → partitionSum C φ r n ≤ B * exp (n*P)) :
    PackingUpper C φ P r (r/2) (exp (K+|P|) * B) := by
  intro D hD p t ht F hF hsep
  let n := ⌊t⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hle : t ≤ n := by simpa [n] using (Nat.lt_floor_add_one t).le
  have hu' : (n:ℝ) - t ≤ 1 := by
    unfold n
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le ht]
  have hm := (partition_bound hu ha (hf.continuous hα) hr (Nat.cast_nonneg n)
    D hD p F hF (hsep.later ha hle)).trans (hb n hn)
  calc
    _ ≤ ∑ x ∈ F, exp (K+|P|-n*P) * D.weight φ 0 n x := by
      apply Finset.sum_le_sum
      intro x _
      unfold weight logCost
      rw [← exp_add,exp_le_exp]
      have he := Visits.total_add A (hf.continuous hα) t (n-t) (D.point x)
      rw [add_sub_cancel] at he
      have ht' := Visits.total_bound A hf.bound (n-t) (A.act t (D.point x))
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at ht'
      have hK := (abs_le.mp (ht'.trans (mul_le_of_le_one_right hf.nonneg hu'))).1
      have hP := (mul_le_mul_of_nonneg_left (le_abs_self P) (sub_nonneg.mpr hle)).trans
        (mul_le_of_le_one_left (abs_nonneg _) hu')
      linarith only [he,hK,hP]
    _ ≤ exp (K+|P|-n*P) * (B * exp (n*P)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hm (exp_pos _).le
    _ = _ := by rw [mul_comm B,← mul_assoc,← exp_add,sub_add_cancel]


end Flows.Anosov.Flow.LeafDistance
