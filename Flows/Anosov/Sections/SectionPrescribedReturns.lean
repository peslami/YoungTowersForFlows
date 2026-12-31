module

public import Flows.Anosov.Sections.SectionContractingRectangle

/-! # Uniform radius for prescribed returns -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}
    {ρ : ℝ}

/-- One radius threshold works for all prescribed
closed rectangles whose vertical and horizontal sides have the two
exclusions of Lemma 16.1. The rectangle need not contain the center. -/
theorem prescribed_returns (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target)
    (hp : ∀ t, 0 < t → A.act t (disk b 0) ≠ disk b 0) (hρ : 0 < ρ) (T : ℝ) :
    ∃ ε > 0, ∃ a > 0, ∀ r : ℝ, 0 < r → r ≤ a → ∀ l u m n : ℝ,
      let I := Icc l u
      let J := Icc m n
      let R := I ×ˢ J
      R ⊆ Icc (-2*r) (2*r) ×ˢ Icc (-2*r) (2*r) →
      (∀ z ∈ frontier I ×ˢ J, ∀ t : ℝ, 0 < t → A.act t (disk b z) ∉ disk b '' R) →
      (∀ z ∈ I ×ˢ frontier J, ∀ t : ℝ, t < 0 → A.act t (disk b z) ∉ disk b '' R) →
      A.Excludes (disk b '' R) T ∧ A.Whole b I J ε ∧
      A.backward.Whole (reverseBox b) J I ε ∧ A.Shrinks b I J ρ ∧
      A.backward.Shrinks (reverseBox b) J I ρ := by
  have h₁ : (0:Coordinates) ∈ (reverseBox b).target := by
    refine ⟨mem_univ _,?_⟩
    change reverseLabels.symm 0 ∈ b.target
    rwa [map_zero]
  obtain ⟨d,hd,t,ht⟩ := shrinks_near hb h₀ hρ
  obtain ⟨f,hf,s,hs⟩ := shrinks_near (reverse_adapted hb) h₁ hρ
  let ε := min d f
  let L := max (2*ε) (max T (max t s))
  have he : 0 < ε := lt_min hd hf
  have hL : 2*ε ≤ L := le_max_left _ _
  obtain ⟨c,hc,g⟩ := exclude_rectangles hb h₀ hp L
  obtain ⟨v,hv,k⟩ := stable_returns hb h₀ hp he hL
  obtain ⟨w,hw,j⟩ := stable_returns (reverse_adapted hb) h₁ (reverse_nonperiodic hp) he hL
  refine ⟨ε,he,min (min c ε) (min v w),by positivity,?_⟩
  intro r hr hr' l u m n I J R ho hx hy
  simp only [le_min_iff] at hr'
  have hbound (a : ℝ) (ha : a ≤ L) : A.Excludes (disk b '' R) a :=
    fun _ hp' _ hq => g r hr hr'.1.1 R ho _ hp' _ ⟨hq.1,hq.2.trans ha⟩
  have hT : max T (max t s) ≤ L := le_max_right _ _
  have hts : max t s ≤ L := (le_max_right _ _).trans hT
  have ho' : J ×ˢ I ⊆ Icc (-2*r) (2*r) ×ˢ Icc (-2*r) (2*r) :=
    fun z hz => ⟨(ho (a := z.swap) ⟨hz.2,hz.1⟩).2,(ho (a := z.swap) ⟨hz.2,hz.1⟩).1⟩
  have hF : A.Whole b I J ε := k r hr hr'.2.1 _ _ ho isClosed_Icc (convex_Icc _ _) hy
  have hB : A.backward.Whole (reverseBox b) J I ε := by
    apply j r hr hr'.2.2 _ _ ho' isClosed_Icc (convex_Icc _ _)
    intro z hz u hu
    rw [backward_act,reverse_disk,reverse_section]
    exact hx _ ⟨hz.2,hz.1⟩ _ (neg_pos.mpr hu)
  have hd' : ε ≤ d := min_le_left _ _
  have hf' : ε ≤ f := min_le_right _ _
  refine ⟨hbound T ((le_max_left _ _).trans hT),hF,hB,
    ht r hr (hr'.1.2.trans hd') ε hd' _ _ ho (hbound t ((le_max_left _ _).trans hts)) hF,
    hs r hr (hr'.1.2.trans hf') ε hf' _ _ ho' ?_ hB⟩
  rw [reverse_section]
  exact (hbound s ((le_max_right _ _).trans hts)).reverse

end Flows.Anosov.Flow
