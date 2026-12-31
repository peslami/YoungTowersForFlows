module

public import Flows.Anosov.RelativeMotion.RelativeCrossing

/-! # Oscillation on a covered interval -/

@[expose] public section
open Set MeasureTheory Real
noncomputable section
namespace Flows.Anosov.Relative

/-- Range from a finite cover.
Bound the length of the connected image by the sum of the local oscillation bounds. -/
theorem range_bound {ι : Type} {J : Set ℝ} {D : ℝ}
    {f : ℝ → ℝ} (s : Finset ι) (W : ι → Set ℝ)
    (hD : 0 ≤ D) (ho : OrdConnected J) (hf : ContinuousOn f J)
    (hc : ∀ x ∈ J, ∃ i ∈ s, x ∈ W i)
    (hd : ∀ i ∈ s, ∀ x ∈ J, ∀ y ∈ J, x ∈ W i → y ∈ W i → |f x - f y| ≤ D) :
    ∀ x ∈ J, ∀ y ∈ J, |f x - f y| ≤ (2*s.card : ℝ) * D := by
  classical
  have hm (i : ι) (h : (J ∩ W i).Nonempty) : ∃ x, x ∈ J ∧ x ∈ W i := h
  choose! z hz using hm
  let K := fun i => Icc (f (z i) - D) (f (z i) + D)
  have hs : f '' J ⊆ ⋃ i ∈ s, K i := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi,hw⟩ := hc x hx
    obtain ⟨ha,hb⟩ := hz i ⟨x,hx,hw⟩
    have hh := abs_le.mp (hd i hi x hx _ ha hw hb)
    exact mem_iUnion₂.mpr ⟨i,hi,by unfold K; constructor <;> linarith⟩
  have hk : IsCompact (⋃ i ∈ s, K i) := s.isCompact_biUnion fun _ _ => isCompact_Icc
  intro x hx y hy
  have ht := (ho.isPreconnected.image f hf).ordConnected.uIcc_subset
    (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)
  rw [← Real.volume_real_interval]
  refine (measureReal_mono (ht.trans hs) hk.measure_lt_top.ne).trans
    ((measureReal_biUnion_finset_le s K).trans ?_)
  have he (i) : volume.real (K i) = 2*D := by
    unfold K
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  simp only [he,Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Flows.Anosov.Relative
