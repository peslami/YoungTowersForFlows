module

public import Flows.Anosov.Sections.SectionFirstOrigins
public import Flows.Anosov.Visits.VisitsDeficit

/-! # Positive tubes between first returns -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Flow
open Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {X : Type} {P : Set X} {d : X → M} {r t : ℝ} {x : X}

/-- Shifting the disk by less than its separation time
in oscillation preserves injectivity. -/
theorem Excludes.shift_injective {T L : ℝ} {g : X → ℝ}
    (h : A.Excludes (d '' P) T) (hi : InjOn d P)
    (hg : ∀ i ∈ P, ∀ j ∈ P, g i - g j ≤ L) (hl : L ≤ T) :
    InjOn (fun x => A.act (g x) (d x)) P := by
  intro x hx y hy he
  let z := A.act (g x) (d x)
  have h₁ : A.act (-g x) z = d x := by unfold z; rw [A.add,neg_add_cancel,A.zero]
  have h₂ : A.act (-g y) z = d y := by
    change A.act (g x) (d x) = A.act (g y) (d y) at he
    unfold z
    rw [he,A.add,neg_add_cancel,A.zero]
  rcases lt_trichotomy (-g x) (-g y) with h₃|h₃|h₃
  · linarith only [h.ordered hg hx hy h₁ h₂ h₃,hl]
  · rw [h₃] at h₁
    exact hi hx hy (h₁.symm.trans h₂)
  linarith only [h.ordered hg hy hx h₂ h₁ h₃,hl]

/-- A shifted disk with oscillation at most L has no
return in the first T − L units of time. -/
theorem Excludes.shift {T L : ℝ} {g : X → ℝ} (h : A.Excludes (d '' P) T)
    (hi : InjOn d P) (ho : ∀ i ∈ P, ∀ j ∈ P, g i - g j ≤ L) (hl : L ≤ T) :
    A.Excludes ((fun z => A.act (g z) (d z)) '' P) (T - L) := by
  rintro _ ⟨x,hx,rfl⟩ s hs ⟨y,hy,he⟩
  let a := -g y + (s + g x)
  have ha : A.act a (d x) = d y := by
    unfold a
    rw [← A.add,← A.add,← he,A.add,neg_add_cancel,A.zero]
  rcases lt_trichotomy a 0 with h₁|h₁|h₁
  · have hh := h.ordered ho hy hx ha (A.zero (d x)) h₁
    unfold a at hh
    linarith [hs.1]
  · rw [h₁,A.zero] at ha
    obtain rfl := hi hx hy ha
    unfold a at h₁
    linarith [hs.1]
  have hh := h.ordered ho hx hy (A.zero (d x)) ha h₁
  unfold a at hh
  linarith [hs.2]

/-- Inside a first return, a visit to the short positive
tube occurs at the original label and at its actual elapsed height.
At the upper endpoint membership is impossible. -/
theorem FirstPositive.tube (h : A.FirstPositive (d '' P) (d x) t)
    (hx : x ∈ P) (hi : InjOn d P) (hg : A.Excludes (d '' P) r)
    {y : X} (hy : y ∈ P) {s v : ℝ} (hs : s ∈ Icc 0 t) (hv : v ∈ Ioc 0 r)
    (he : A.act s (d x) = A.act v (d y)) : x = y ∧ s = v := by
  rcases lt_trichotomy s v with h₁|h₁|h₁
  · apply False.elim (hg _ (mem_image_of_mem d hy) (-s+v) ⟨by linarith,by linarith [hs.1,hv.2]⟩ _)
    rw [← A.add,← he,A.add,neg_add_cancel,A.zero]
    exact mem_image_of_mem d hx
  · subst s
    have hh := congrArg (A.act (-v)) he
    rw [A.add,A.add,neg_add_cancel,A.zero,A.zero] at hh
    exact ⟨hi hx hy hh,rfl⟩
  apply False.elim (h.2.2 (-v+s) ⟨by linarith,by linarith [hs.2,hv.1]⟩ _)
  rw [← A.add,he,A.add,neg_add_cancel,A.zero]
  exact mem_image_of_mem d hy

variable [MeasurableSpace M] [BorelSpace M] {χ : M → ℝ}

/-- The entire visit integral on each return is
bounded by the tube height, and vanishes outside the visit labels. -/
theorem FirstPositive.visit_bound (h : A.FirstPositive (d '' P) (d x) t)
    (hx : x ∈ P) (hi : InjOn d P) (hg : A.Excludes (d '' P) r)
    (hr : 0 < r) (hc : Visit χ) (Z : Set X)
    (hu : ∀ q, 0 < χ q → ∃ y ∈ P, y ∈ Z ∧ ∃ v ∈ Ioo 0 r, q = A.act v (d y)) :
    total A χ t (d x) ≤ r ∧ (x ∉ Z → total A χ t (d x) = 0) := by
  have ht : r < t := lt_of_not_ge fun h₁ =>
    hg _ (mem_image_of_mem d hx) t ⟨h.1,h₁⟩ h.2.1
  have hh (s : ℝ) (hs : s ∈ Icc 0 t) (hp : 0 < χ (A.act s (d x))) : x ∈ Z ∧ s < r := by
    obtain ⟨y,hy,hz,v,hv,he⟩ := hu _ hp
    obtain ⟨rfl,rfl⟩ := h.tube hx hi hg hy hs ⟨hv.1,hv.2.le⟩ he
    exact ⟨hz,hv.2⟩
  have hz (s : ℝ) (hs : s ∈ Icc 0 t) (he : x ∉ Z ∨ r ≤ s) : χ (A.act s (d x)) = 0 := by
    apply le_antisymm _ (hc.bounds _).1
    apply le_of_not_gt
    intro hp
    exact he.elim (fun hn => hn (hh s hs hp).1) (fun hn => (hh s hs hp).2.not_ge hn)
  unfold total
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hc.integrable A (d x) 0 r)
      (hc.integrable A (d x) r t)]
    have he : (∫ s in r..t, χ (A.act s (d x))) = ∫ _ in r..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.le]
      exact fun s hs => hz s ⟨hr.le.trans hs.1,hs.2⟩ (.inr hs.1)
    rw [he,intervalIntegral.integral_zero,add_zero]
    refine (intervalIntegral.integral_mono_on hr.le (hc.integrable A (d x) 0 r)
      (intervalIntegrable_const (c := (1:ℝ))) (fun _ _ => (hc.bounds _).2)).trans ?_
    simp
  intro hn
  have he : (∫ s in (0:ℝ)..t, χ (A.act s (d x))) = ∫ _ in (0:ℝ)..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h.1.le]
    exact fun s hs => hz s hs (.inl hn)
  rw [he,intervalIntegral.integral_zero]

end Flows.Anosov.Flow
