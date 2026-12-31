module

public import Flows.Anosov.Scales.ScalesOneEndWitness

/-! # Joining intervals for the stable upper bound -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {I Z : Set ℝ} {c d m p q η σ : ℝ}

/-- Stable upper bound.
Keep the constants uniform over short unstable intervals meeting the specified set. -/
def StableUpper (U : Passage.Box A) (I Z : Set ℝ) (c d η : ℝ) :=
  ∃ C > 0, ∃ ε > 0, ∀ a b : ℝ, a < b →
    Icc a b ⊆ I → (Icc a b ∩ Z).Nonempty → b-a < ε →
    ∀ z ∈ Icc c d, ∀ t ∈ Icc c d,
      |(A.coefficients U.b).time a b z t| ≤ C * (b-a) * |t-z|^η

/-- Joining adjacent intervals.
Split the circuit at their common endpoint. -/
theorem StableUpper.join (h : StableUpper U I Z c m η) (h' : StableUpper U I Z m d η)
    (hi : I ⊆ ball (0:ℝ) U.r) (hj : Icc c d ⊆ ball (0:ℝ) U.r)
    (hm : m ∈ Icc c d) (he : 0 ≤ η) : StableUpper U I Z c d η := by
  obtain ⟨C,hC,ε,hε,h₁⟩ := h
  obtain ⟨D,hD,r,hr,h₂⟩ := h'
  refine ⟨C+D,add_pos hC hD,min ε r,lt_min hε hr,?_⟩
  intro a b hab ha hz hw
  have hl := h₁ a b hab ha hz (lt_min_iff.mp hw).1
  have hu := h₂ a b hab ha hz (lt_min_iff.mp hw).2
  have h₀ := sub_pos.mpr hab
  have g (z) (hz : z ∈ Icc c d) (t) (ht : t ∈ Icc c d) (hzt : z ≤ t) :
      |(A.coefficients U.b).time a b z t| ≤ (C+D) * (b-a) * |t-z|^η := by
    rcases le_total t m with h|h
    · refine (hl z ⟨hz.1,hzt.trans h⟩ t ⟨ht.1,h⟩).trans ?_
      gcongr
      exact le_add_of_nonneg_right hD.le
    rcases le_total m z with h'|h'
    · refine (hu z ⟨h',hz.2⟩ t ⟨h,ht.2⟩).trans ?_
      gcongr
      exact le_add_of_nonneg_left hC.le
    have hs := sides U
    have ha' := inner_labels U (hi (ha (left_mem_Icc.mpr hab.le)))
    have hb' := inner_labels U (hi (ha (right_mem_Icc.mpr hab.le)))
    have hf := hj.trans (inner_labels U)
    rw [Circulation.Form.split_y _ _ _ _ _ m
      (hs.vertical _ ha' _ (hf hz) _ (hf hm)) (hs.vertical _ ha' _ (hf hm) _ (hf ht))
      (hs.vertical _ hb' _ (hf hz) _ (hf hm)) (hs.vertical _ hb' _ (hf hm) _ (hf ht)),
      add_mul,add_mul]
    refine (abs_add_le _ _).trans (add_le_add
      ((hl z ⟨hz.1,h'⟩ m (right_mem_Icc.mpr hm.1)).trans ?_)
      ((hu m (left_mem_Icc.mpr hm.2) t ⟨h,ht.2⟩).trans ?_))
    · rw [abs_of_nonneg (sub_nonneg.mpr h'),abs_of_nonneg (sub_nonneg.mpr hzt)]
      gcongr
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr hzt)]
    gcongr
  intro z hz' t ht
  rcases le_total z t with h|h
  · exact g z hz' t ht h
  rw [Circulation.Form.reverse_y _ a b t z,abs_neg,abs_sub_comm]
  exact g t ht z hz' h

/-- Finite subdivision.
Apply the short upper bounds throughout the full interval. -/
theorem upper_of_short (hi : I ⊆ ball (0:ℝ) U.r)
    (hj : Icc c d ⊆ ball (0:ℝ) U.r) (hcd : c < d) (he : 0 ≤ η) (hs : 0 < σ)
    (h : ∀ p q, p < q → Icc p q ⊆ Icc c d → q-p < σ → StableUpper U I Z p q η) :
    StableUpper U I Z c d η := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((d-c)/σ)
  replace hn := (div_lt_iff₀ hs).mp hn
  induction n generalizing d with
  | zero => simp at hn; linarith
  | succ n ih =>
    rcases lt_or_ge (d-c) σ with hg|hg
    · exact h c d hcd Subset.rfl hg
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    obtain ⟨m,hm,ht⟩ := exists_between (show max c (d-σ) < min d (c+n*σ) by
      rw [max_lt_iff,lt_min_iff,lt_min_iff]
      exact ⟨⟨hcd,by linarith⟩,⟨by linarith,by linarith⟩⟩)
    obtain ⟨hc,hm'⟩ := max_lt_iff.mp hm
    obtain ⟨hd,ht'⟩ := lt_min_iff.mp ht
    have h₁ := Icc_subset_Icc (le_refl c) hd.le
    have h₂ := Icc_subset_Icc hc.le (le_refl d)
    have hp := ih (h₁.trans hj) hc (fun _ _ hp hi => h _ _ hp (hi.trans h₁)) (by linarith)
    exact hp.join (h m d hd h₂ (by linarith)) hi hj ⟨hc.le,hd.le⟩ he

/-- Extension of both estimates.
Keep detection on a fixed short subinterval. -/
theorem one_end_of_short (hi : I ⊆ ball (0:ℝ) U.r)
    (hj : Icc c d ⊆ ball (0:ℝ) U.r) (hcd : c < d)
    (hpq : p < q) (hk : Icc p q ⊆ Icc c d) (he : 0 ≤ η) (hs : 0 < σ)
    (h : ∀ s t, s < t → Icc s t ⊆ Icc c d → t-s < σ → OneEnd U I Z s t s t η) :
    OneEnd U I Z c d p q η := by
  have hh : StableUpper U I Z c d η := by
    apply upper_of_short hi hj hcd he hs
    intro s t hst hu hv
    obtain ⟨_,_,C,hC,ε,hε,hb⟩ := h s t hst hu hv
    exact ⟨C,hC,ε,hε,fun _ _ ha hi hz hw => (hb _ _ ha hi hz hw).2⟩
  obtain ⟨C,hC,ε,hε,hb⟩ := hh
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min hpq (show p < p+σ by linarith))
  have huq := Icc_subset_Icc (le_refl p) (lt_min_iff.mp hu').1.le
  obtain ⟨L,hL,_,_,r,hr,hw⟩ := h p u hu (huq.trans hk) (by linarith [(lt_min_iff.mp hu').2])
  refine ⟨L,hL,C,hC,min ε r,lt_min hε hr,?_⟩
  intro a b hab ha hz hl
  obtain ⟨s,hs,t,ht,hst⟩ := (hw a b hab ha hz (lt_min_iff.mp hl).2).1
  exact ⟨⟨s,huq hs,t,huq ht,hst⟩,hb a b hab ha hz (lt_min_iff.mp hl).1⟩

end Flows.Anosov.Scales
