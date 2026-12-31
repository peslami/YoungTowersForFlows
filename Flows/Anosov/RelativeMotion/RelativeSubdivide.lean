module

public import Flows.Anosov.RelativeMotion.RelativeJoin

/-! # Extending the stable interval -/

@[expose] public section
open Set Filter Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U : Box A} {I J : Set ℝ}
    {r D B q y c δ : ℝ}

/-- Joining at a specified label.
Keep the original normalization on the part containing the reference label. -/
theorem join_at (hc : c ∈ J) (hy : y ∈ J)
    (h₁ : ∀ a ∈ J ∩ Iic c, ∃ l, Limit s U I (J ∩ Iic c) a r D B q l)
    (h₂ : ∀ a ∈ J ∩ Ici c, ∃ l, Limit s U I (J ∩ Ici c) a r D B q l) :
    ∃ l, Limit s U I J y r (D+D) (2*exp D*B) q l := by
  have hf : MapsTo (fun z => min z c) J (J ∩ Iic c) := by
    intro z hz
    refine ⟨?_,min_le_right z c⟩
    change min z c ∈ J
    rcases le_total z c with h|h
    · rwa [min_eq_left h]
    rwa [min_eq_right h]
  have hg : MapsTo (fun z => max z c) J (J ∩ Ici c) := by
    intro z hz
    refine ⟨?_,le_max_right z c⟩
    change max z c ∈ J
    rcases le_total z c with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  have hl := continuous_id.min (continuous_const (y := c))
  have hr := continuous_id.max (continuous_const (y := c))
  rcases le_total y c with h|h
  · obtain ⟨l,hl'⟩ := h₁ y ⟨hy,h⟩
    obtain ⟨k,hk'⟩ := h₂ c ⟨hc,le_refl c⟩
    refine ⟨_,hl'.join hk' hl hr inter_subset_left inter_subset_left hf hg ?_
      ⟨min_eq_left h,max_eq_right h⟩⟩
    intro z _
    rcases le_total z c with hz|hz
    · exact Or.inl ⟨min_eq_left hz,max_eq_right hz⟩
    exact Or.inr ⟨min_eq_right hz,max_eq_left hz⟩
  obtain ⟨l,hl'⟩ := h₂ y ⟨hy,h⟩
  obtain ⟨k,hk'⟩ := h₁ c ⟨hc,le_refl c⟩
  refine ⟨_,hl'.join hk' hr hl inter_subset_left inter_subset_left hg hf ?_
    ⟨max_eq_left h,min_eq_right h⟩⟩
  intro z _
  rcases le_total z c with hz|hz
  · exact Or.inr ⟨max_eq_right hz,min_eq_left hz⟩
  exact Or.inl ⟨max_eq_left hz,min_eq_right hz⟩

/-- Relaxing the constants.
Cover a single subinterval with the bounds for a joined interval. -/
theorem Limit.enlarge {l : ℝ → ℝ → ℝ} (h : Limit s U I J y r D B q l) (hy : y ∈ J) :
    ∃ k, Limit s U I J y r (D+D) (2*exp D*B) q k := by
  refine ⟨_,h.join h continuous_id (continuous_const (y := y)) Subset.rfl Subset.rfl
    (fun _ hz => hz) (fun _ _ => hy) (fun _ _ => Or.inl ⟨rfl,rfl⟩) ⟨rfl,rfl⟩⟩

/-- For Lemma 13.1. Repeated subdivision.
Double the admissible width while keeping the same convergence rate. -/
theorem subdivide (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hs : ∀ U ∈ s, ∀ I ⊆ ball (0:ℝ) U.r, ∀ J ⊆ ball (0:ℝ) U.r,
      OrdConnected J → ∀ y ∈ J, J ⊆ ball y δ → ∃ l, Limit s U I J y r D B q l)
    (n : ℕ) :
    ∃ D B : ℝ, 0 ≤ D ∧ 0 ≤ B ∧
      ∀ U ∈ s, ∀ I ⊆ ball (0:ℝ) U.r, ∀ J ⊆ ball (0:ℝ) U.r,
      OrdConnected J → ∀ a b : ℝ, J ⊆ Icc a b → b-a < 2^n*δ →
        ∀ y ∈ J, ∃ l, Limit s U I J y r D B q l := by
  induction n with
  | zero =>
    refine ⟨D,B,hD,hB,?_⟩
    intro U hu I hI J hJ ho a b hj hd y hy
    rw [pow_zero,one_mul] at hd
    refine hs U hu I hI J hJ ho y hy ?_
    intro z hz
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [(hj hz).1,(hj hz).2,(hj hy).1,(hj hy).2]
  | succ n ih =>
    obtain ⟨d,k,hd,hk,h⟩ := ih
    refine ⟨d+d,2*exp d*k,by positivity,by positivity,?_⟩
    intro U hu I hI J hJ ho a b hj hl y hy
    let c := (a+b)/2
    rw [pow_succ,mul_assoc,mul_left_comm] at hl
    have ha : c-a < 2^n*δ := by unfold c; linarith
    have hb : b-c < 2^n*δ := by unfold c; linarith
    by_cases hc : c ∈ J
    · exact join_at hc hy
        (h U hu I hI _ (inter_subset_left.trans hJ) (ho.inter ordConnected_Iic)
          a c (fun _ hz => ⟨(hj hz.1).1,hz.2⟩) ha)
        (h U hu I hI _ (inter_subset_left.trans hJ) (ho.inter ordConnected_Ici)
          c b (fun _ hz => ⟨hz.2,(hj hz.1).2⟩) hb)
    have hh : ∃ l, Limit s U I J y r d k q l := by
      rcases le_total y c with h₀|h₀
      · refine h U hu I hI J hJ ho a c ?_ ha y hy
        intro z hz
        exact ⟨(hj hz).1,le_of_not_gt fun h' => hc (ho.out hy hz ⟨h₀,h'.le⟩)⟩
      refine h U hu I hI J hJ ho c b ?_ hb y hy
      intro z hz
      exact ⟨le_of_not_gt fun h' => hc (ho.out hz hy ⟨h'.le,h₀⟩),(hj hz).2⟩
    obtain ⟨l,h'⟩ := hh
    exact h'.enlarge hy

end Flows.Anosov.Relative
