module

public import Flows.Framework.Plaques.UnstableIntegral

/-! # Unit levels of the preceding unstable interval -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
noncomputable section

/-- Translated level. Level zero lies next
to the current origin. Retain the lower endpoint at departure. -/
def levelWindow (τ : ℝ) (i : ℕ) := Ico (max (-1) ((i : ℝ)-τ)) 0

/-- Level membership. Before translation
the level is the intersection with a negative unit interval. -/
theorem window_iff (τ s : ℝ) (i : ℕ) :
    s ∈ levelWindow τ i ↔ s-i ∈ Ico (-τ) 0 ∩ Ico (-(i:ℝ)-1) (-(i:ℝ)) := by
  simp only [levelWindow,mem_Ico,mem_inter_iff,max_le_iff]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨⟨by linarith,by linarith [(Nat.cast_nonneg (α := ℝ) i)]⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨h₁,_⟩,h₂,h₃⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

/-- Decomposition by delay.
The ceiling of the negative height determines the unique level.
Translation preserves Lebesgue measure on the full time axis. -/
theorem level_sum {τ : ℝ} {k : ℝ → ℝ} (hk : IntegrableOn k (Ico (-τ) 0)) :
    HasSum (fun i : ℕ => ∫ s in levelWindow τ i, k (s-i))
      (∫ v in Ico (-τ) 0, k v) := by
  let A (i : ℕ) := Ico (-τ) 0 ∩ Ico (-(i:ℝ)-1) (-(i:ℝ))
  have hm (i) : MeasurableSet (A i) := measurableSet_Ico.inter measurableSet_Ico
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j h
    apply disjoint_left.mpr
    rintro v ⟨_,hi,hi'⟩ ⟨_,hj,hj'⟩
    rcases lt_or_gt_of_ne h with h | h
    · have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      linarith
  have hu : ⋃ i, A i = Ico (-τ) 0 := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro v hv
    have hn : 0 < ⌈-v⌉₊ := Nat.lt_ceil.mpr (by simp [hv.2])
    obtain ⟨i,he⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h₁ := Nat.le_ceil (-v)
    have h₂ := Nat.ceil_lt_add_one (neg_nonneg.mpr hv.2.le)
    rw [he,Nat.cast_succ] at h₁ h₂
    exact mem_iUnion.mpr ⟨i,hv,by linarith,by linarith⟩
  have hs := hasSum_integral_iUnion hm hd (show IntegrableOn k (⋃ i, A i) by rwa [hu])
  rw [hu] at hs
  refine hs.congr_fun fun i => ?_
  rw [← integral_indicator (show MeasurableSet (levelWindow τ i) from measurableSet_Ico),
    ← integral_indicator (hm i),← integral_sub_right_eq_self ((A i).indicator k) (i:ℝ)]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    simp only [indicator,window_iff,A]
    split_ifs <;> rfl

end
end Flows.Framework
