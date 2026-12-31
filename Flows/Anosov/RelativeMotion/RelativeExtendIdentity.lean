module

public import Flows.Anosov.RelativeMotion.RelativeSignedConstant

/-! # Extension to arbitrary inner rectangles -/

@[expose] public section
open Set Filter Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
open Visits Passage
variable {ε : ℝ} {I : Set ℝ} {R : ℝ → ℝ → Prop} {a b c d : ℝ}

/-- Interval subdivision.
Apply the short interval identity on a finite partition. -/
theorem extend_short (he : 0 < ε)
    (h : ∀ x y : ℝ, x < y → Icc x y ⊆ I → y-x < ε → R x y)
    (hs : ∀ x z y : ℝ, x < z → z < y → Icc x y ⊆ I → R x z → R z y → R x y)
    (hab : a < b) (hi : Icc a b ⊆ I) : R a b := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/ε)
  have hw := (div_lt_iff₀ he).mp hn
  clear hn
  induction n generalizing a b with
  | zero => simp at hw; linarith
  | succ n ih =>
    by_cases hh : b-a < ε
    · exact h a b hab hi hh
    have hn : 1 ≤ (n:ℝ) := by
      cases n
      · simp only [Nat.cast_succ,Nat.cast_zero,zero_add,one_mul] at hw
        exact (hh hw).elim
      exact_mod_cast Nat.succ_pos _
    let z := (a+b)/2
    have ha : a < z := by unfold z; linarith
    have hb : z < b := by unfold z; linarith
    rw [Nat.cast_succ,add_mul,one_mul] at hw
    have ht : ε ≤ n*ε := le_mul_of_one_le_left he.le hn
    refine hs a z b ha hb hi (ih ha ((Icc_subset_Icc le_rfl hb.le).trans hi) ?_)
      (ih hb ((Icc_subset_Icc ha.le le_rfl).trans hi) ?_)
    all_goals unfold z; linarith

variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {U : Passage.Box A} {B : MeasuredBox μ U}
    {V : Volume M} {k : ℝ}

/-- Rectangular subdivision.
Extend across both directions using additivity and null edges. -/
theorem extend_identity (he : 0 < ε)
    (h : ∀ a b c d : ℝ, a < b → c < d →
      Icc a b ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r → b-a < ε → d-c < ε →
      diskSign V U * (A.coefficients U.b).time a b c d =
        k * B.m.real (Icc a b ×ˢ Icc c d))
    (hab : a < b) (hcd : c < d)
    (hi : Icc a b ⊆ ball (0:ℝ) U.r) (hj : Icc c d ⊆ ball (0:ℝ) U.r) :
    diskSign V U * (A.coefficients U.b).time a b c d =
      k * B.m.real (Icc a b ×ˢ Icc c d) := by
  let := B.finite
  let R (x y z t : ℝ) := diskSign V U * (A.coefficients U.b).time x y z t =
      k * B.m.real (Ioc x y ×ˢ Ioc z t)
  have H := sides U
  have hx (x y) (hxy : x < y) (hI : Icc x y ⊆ ball (0:ℝ) U.r) (he' : y-x < ε) :
      R x y c d := by
    refine extend_short (R := R x y) he ?_ ?_ hcd hj
    · intro z t hzt hJ ht
      unfold R
      rw [← measureReal_congr (cell_ae B hxy.le hzt.le (hI.trans (inner_labels U))
        (hJ.trans (inner_labels U)))]
      exact h x y z t hxy hzt hI hJ he' ht
    intro z u t hzu hut hJ h₁ h₂
    have i := hI.trans (inner_labels U)
    have j := hJ.trans (inner_labels U)
    have h₀ := i (left_mem_Icc.mpr hxy.le)
    have h₃ := i (right_mem_Icc.mpr hxy.le)
    have hz := j (left_mem_Icc.mpr (hzu.trans hut).le)
    have hu := j ⟨hzu.le,hut.le⟩
    have ht := j (right_mem_Icc.mpr (hzu.trans hut).le)
    unfold R at h₁ h₂ ⊢
    rw [Circulation.Form.split_y _ _ _ _ _ u (H.vertical _ h₀ _ hz _ hu)
      (H.vertical _ h₀ _ hu _ ht) (H.vertical _ h₃ _ hz _ hu) (H.vertical _ h₃ _ hu _ ht),
      mul_add,h₁,h₂,← Ioc_union_Ioc_eq_Ioc hzu.le hut.le,prod_union,
      measureReal_union (disjoint_prod.mpr (Or.inr (Ioc_disjoint_Ioc_of_le le_rfl)))
        (measurableSet_Ioc.prod measurableSet_Ioc),mul_add]
  rw [measureReal_congr (cell_ae B hab.le hcd.le (hi.trans (inner_labels U))
    (hj.trans (inner_labels U)))]
  refine extend_short (R := fun x y => R x y c d) he hx ?_ hab hi
  intro x u y hxu huy hI h₁ h₂
  have i := hI.trans (inner_labels U)
  have j := hj.trans (inner_labels U)
  have h₀ := j (left_mem_Icc.mpr hcd.le)
  have h₃ := j (right_mem_Icc.mpr hcd.le)
  have hx := i (left_mem_Icc.mpr (hxu.trans huy).le)
  have hu := i ⟨hxu.le,huy.le⟩
  have hy := i (right_mem_Icc.mpr (hxu.trans huy).le)
  unfold R at h₁ h₂ ⊢
  rw [Circulation.Form.split_x _ _ _ _ _ u (H.horizontal _ hx _ hu _ h₀)
    (H.horizontal _ hu _ hy _ h₀) (H.horizontal _ hx _ hu _ h₃) (H.horizontal _ hu _ hy _ h₃),
    mul_add,h₁,h₂,← Ioc_union_Ioc_eq_Ioc hxu.le huy.le,union_prod,
    measureReal_union (disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl)))
      (measurableSet_Ioc.prod measurableSet_Ioc),mul_add]

end Flows.Anosov.Relative
