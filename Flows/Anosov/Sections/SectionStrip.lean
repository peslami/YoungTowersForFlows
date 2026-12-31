module

public import Flows.Anosov.Sections.SectionBothReturns

/-! # Uniqueness of inverse branches -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}

/-- Uniqueness of a continuous inverse branch.
The two continuous label maps agree at one interior point. An
intersection of their images can occur only at equal parameters.
The conclusion includes both endpoints. -/
theorem same_branch {a b c : ℝ} {f g : ℝ → ℝ} (hc : c ∈ Ioo a b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hi : InjOn f (Icc a b)) (he : f c = g c)
    (hu : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x = g y → x = y) :
    EqOn f g (Icc a b) := by
  have hab := hc.1.trans hc.2
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have hc' := Ioo_subset_Icc_self hc
  have hg' := hg.mono (Ioo_subset_Icc_self (a := a) (b := b))
  have same (l r : ℝ) (hl : l ∈ Icc a b) (hr : r ∈ Icc a b)
      (hl' : l ∉ Ioo a b) (hr' : r ∉ Ioo a b) (h₁ : f l < f c) (h₂ : f c < f r) :
      EqOn f g (Ioo a b) := by
    intro x hx
    have h₃ : f l ≤ g x := by
      by_contra! h
      obtain ⟨w,hw,hw'⟩ := isPreconnected_Ioo.intermediate_value hx hc hg'
        (show f l ∈ Icc (g x) (g c) from ⟨h.le,he ▸ h₁.le⟩)
      exact hl' ((hu l hl w (Ioo_subset_Icc_self hw) hw'.symm).symm ▸ hw)
    have h₄ : g x ≤ f r := by
      by_contra! h
      obtain ⟨w,hw,hw'⟩ := isPreconnected_Ioo.intermediate_value hc hx hg'
        (show f r ∈ Icc (g c) (g x) from ⟨he ▸ h₂.le,h.le⟩)
      exact hr' ((hu r hr w (Ioo_subset_Icc_self hw) hw'.symm).symm ▸ hw)
    obtain ⟨w,hw,hw'⟩ := isPreconnected_Icc.intermediate_value hl hr hf
      (show g x ∈ Icc (f l) (f r) from ⟨h₃,h₄⟩)
    exact (congrArg f (hu w hw x (Ioo_subset_Icc_self hx) hw')).symm.trans hw'
  apply EqOn.of_subset_closure _ hf hg Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  rcases hf.strictMonoOn_of_injOn_Icc' hab.le hi with h|h
  · exact same a b ha hb (by simp) (by simp) (h ha hc' hc.1) (h hc' hb hc.2)
  exact same b a hb ha (by simp) (by simp) (h hc' hb hc.2) (h ha hc' hc.1)

variable {I J : Set ℝ}
variable {x y u w ε : ℝ}

/-- First visits and whole returns in both directions.
A link records only its endpoints. Its elapsed time is unique. -/
def Link (A : Flow M) (b : Chart M) (I J : Set ℝ) (x y u w : ℝ) : Prop :=
  ∃ t : ℝ, A.FirstPositive (disk b '' (I ×ˢ J)) (disk b (x,y)) t ∧
    A.act t (disk b (x,y)) = disk b (u,w)

/-- Whole returns in both directions. -/
structure TwoSided (A : Flow M) (b : Chart M) (I J : Set ℝ) (ε : ℝ) : Prop where
  target : ∀ z ∈ I ×ˢ J, (z,(0:ℝ)) ∈ b.target
  forward : A.Whole b I J ε
  reverse : A.backward.Whole (reverseBox b) J I ε

/-- Uniqueness of the unstable arrival coordinate.
Compare at the second starting point using the full stable return. -/
theorem TwoSided.unique (h : A.TwoSided b I J ε)
    {v a c : ℝ} (hx : x ∈ I) (hy : y ∈ J) (hu : u ∈ I) (hw : w ∈ J)
    (hv : v ∈ J) (ha : a ∈ I) (hc : c ∈ J)
    (h₁ : A.Link b I J x y u w) (h₂ : A.Link b I J x v a c) : u = a := by
  obtain ⟨t,ht,ht'⟩ := h₁
  obtain ⟨s,hs,hs'⟩ := h₂
  obtain ⟨τ,Y,k,hk⟩ := h.forward x hx y hy u hu w hw t ht ht'
  rw [hs.unique (hk v hv).2,k.arrival v hv] at hs'
  have hj := h.target (u,Y v) ⟨hu,interior_subset (hk v hv).1⟩
  have he := b.symm.injOn hj (h.target (a,c) ⟨ha,hc⟩) hs'
  exact congrArg (fun z : Coordinates => z.1.1) he

/-- Whole preceding returns in the original coordinates. -/
theorem TwoSided.branch (h : A.TwoSided b I J ε)
    (hx : x ∈ I) (hy : y ∈ J) (hu : u ∈ I) (hw : w ∈ J)
    (h₁ : A.Link b I J x y u w) :
    ∃ B : ℝ → ℝ, ContinuousOn B I ∧ B u = x ∧
      ∀ z ∈ I, B z ∈ interior I ∧ A.Link b I J (B z) y z w := by
  obtain ⟨t,ht,he⟩ := h₁
  have hm {a c : ℝ} (ha : a ∈ I) (hc : c ∈ J) : disk b (a,c) ∈ disk b '' (I ×ˢ J) :=
    mem_image_of_mem _ (show (a,c) ∈ I ×ˢ J from ⟨ha,hc⟩)
  have h₂ := (first_reverse (hm hx hy) (hm hu hw) he).mp ht
  have h₃ : A.backward.act t (disk b (u,w)) = disk b (x,y) := by
    rw [backward_act,← he,A.add,neg_add_cancel,A.zero]
  have hr := h.reverse w hw u hu y hy x hx t
  rw [reverse_section,reverse_disk,reverse_disk] at hr
  obtain ⟨τ,B,k,hk⟩ := hr h₂ h₃
  refine ⟨B,k.label,k.reference.2,?_⟩
  intro z hz
  obtain ⟨hi,hp⟩ := hk z hz
  rw [reverse_disk] at hp
  have hf := k.arrival z hz
  rw [reverse_disk,reverse_disk,backward_act] at hf
  have he' : A.act (τ z) (disk b (B z,y)) = disk b (z,w) := by
    change A.act (-(τ z)) (disk b (z,w)) = disk b (B z,y) at hf
    rw [← hf,A.add,add_neg_cancel,A.zero]
  exact ⟨hi,τ z,(first_reverse (hm (interior_subset hi) hy) (hm hz hw) he').mpr hp,he'⟩

/-- The strip identity in Lemma 16.2.
Given one actual visit, choose the inverse branch at its terminal
stable coordinate. The stable image on that branch is independent
of the terminal unstable coordinate, including its endpoints. -/
theorem TwoSided.strip {a d : ℝ} (h : A.TwoSided b (Icc a d) J ε)
    (had : a < d) (hx : x ∈ Icc a d) (hy : y ∈ J) (hu : u ∈ Icc a d) (hw : w ∈ J)
    (h₁ : A.Link b (Icc a d) J x y u w) :
    ∃ B Y : ℝ → ℝ, ContinuousOn B (Icc a d) ∧ ContinuousOn Y J ∧ B u = x ∧ Y y = w ∧
      MapsTo B (Icc a d) (interior (Icc a d)) ∧ MapsTo Y J (interior J) ∧
      ∀ z ∈ Icc a d, ∀ v ∈ J, A.Link b (Icc a d) J (B z) v z (Y v) := by
  obtain ⟨B,hB,hx',hB'⟩ := h.branch hx hy hu hw h₁
  have hI : MapsTo B (Icc a d) (Icc a d) :=
    fun z hz => interior_subset (hB' z hz).1
  have hi : InjOn B (Icc a d) := by
    intro z hz z' hz' he
    have hk := (hB' z' hz').2
    rw [← he] at hk
    exact h.unique (hI hz) hy hz hw hy hz' hw (hB' z hz).2 hk
  obtain ⟨c,hc⟩ := exists_between had
  have hc' : c ∈ Icc a d := ⟨hc.1.le,hc.2.le⟩
  obtain ⟨t,ht,he⟩ := (hB' c hc').2
  obtain ⟨τ,Y,k,hk⟩ := h.forward _ (hI hc') _ hy _ hc' _ hw t ht he
  refine ⟨B,Y,hB,k.label,hx',k.reference.2,
    fun z hz => (hB' z hz).1,fun v hv => (hk v hv).1,?_⟩
  intro z hz v hv
  have hY := interior_subset (hk v hv).1
  obtain ⟨D,hD,hcD,hD'⟩ := h.branch (hI hc') hv hc' hY
    ⟨τ v,(hk v hv).2,k.arrival v hv⟩
  have hBD : EqOn B D (Icc a d) := by
    apply same_branch (show c ∈ Ioo a d from hc) hB hD hi hcD.symm
    intro l hl r hr he'
    have hd' := (hD' r hr).2
    rw [← he'] at hd'
    exact h.unique (hI hl) hy hl hw hv hr hY (hB' l hl).2 hd'
  rw [hBD hz]
  exact (hD' z hz).2

end Flows.Anosov.Flow
