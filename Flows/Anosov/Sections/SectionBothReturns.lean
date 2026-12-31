module

public import Flows.Anosov.Sections.SectionStableReturns

/-! # First returns in both time directions -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}

variable {I J : Set ℝ} {p q : M} {R : Set M} {s t : ℝ}

/-- The time of a first return is unique. -/
theorem FirstPositive.unique (ht : A.FirstPositive R p t)
    (hs : A.FirstPositive R p s) : t = s := by
  apply le_antisymm
  · exact le_of_not_gt fun h => ht.2.2 s ⟨hs.1,h⟩ hs.2.1
  exact le_of_not_gt fun h => hs.2.2 t ⟨ht.1,h⟩ ht.2.1

/-- Reverse the first return.
Membership of the initial point is needed for the reverse arrival. -/
theorem first_reverse (hp : p ∈ R) (hq : q ∈ R) (he : A.act t p = q) :
    A.FirstPositive R p t ↔ A.backward.FirstPositive R q t := by
  subst q
  constructor
  · intro h
    refine ⟨h.1,by rwa [backward_act,A.add,neg_add_cancel,A.zero],?_⟩
    intro s hs
    rw [backward_act,A.add]
    exact h.2.2 _ ⟨by linarith [hs.2],by linarith [hs.1]⟩
  intro h
  refine ⟨h.1,hq,?_⟩
  intro s hs
  have h' := h.2.2 (t-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
  rwa [backward_act,A.add,show -(t-s)+t=s by ring] at h'

omit [ChartedSpace Space M] in
/-- Exchanging coordinates preserves the disk over a rectangle. -/
theorem reverse_section (b : Chart M) (I J : Set ℝ) :
    disk (reverseBox b) '' (J ×ˢ I) = disk b '' (I ×ˢ J) := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.swap,⟨hz.2,hz.1⟩,(reverse_disk b z).symm⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨z.swap,⟨hz.2,hz.1⟩,reverse_disk b z.swap⟩

/-- Whole stable returns on a rectangle.
This property concerns actual visits. Existence almost everywhere
is a separate assertion about the transverse measure. -/
def Whole (A : Flow M) (b : Chart M) (I J : Set ℝ) (ε : ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ J, ∀ u ∈ I, ∀ w ∈ J, ∀ t : ℝ,
  A.FirstPositive (disk b '' (I ×ˢ J)) (disk b (x,y)) t →
  A.act t (disk b (x,y)) = disk b (u,w) →
  ∃ τ Y, A.Continuation b J x y u w t ε τ Y ∧
    ∀ v ∈ J, Y v ∈ interior J ∧
      A.FirstPositive (disk b '' (I ×ˢ J)) (disk b (x,v)) (τ v)

/-- Both directions on the same small rectangle.
Choose the time tolerance and the exclusion time before the radius.
The sides are obtained from Lemma 16.1. -/
theorem both_returns (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target)
    (hp : ∀ t, 0 < t → A.act t (disk b 0) ≠ disk b 0)
    {ε T : ℝ} (he : 0 < ε) (hT : 2*ε ≤ T) :
    ∃ a > 0, ∀ r : ℝ, 0 < r → r ≤ a → ∃ l u d e : ℝ,
      let I := Icc l u
      let J := Icc d e
      let R := I ×ˢ J
      Icc (-r) r ×ˢ Icc (-r) r ⊆ R ∧ R ⊆ Icc (-2*r) (2*r) ×ˢ Icc (-2*r) (2*r) ∧
      (∀ z ∈ R, (z,(0:ℝ)) ∈ b.target) ∧
      (∀ z ∈ frontier I ×ˢ J, ∀ t : ℝ, 0 < t → A.act t (disk b z) ∉ disk b '' R) ∧
      (∀ z ∈ I ×ˢ frontier J, ∀ t : ℝ, t < 0 → A.act t (disk b z) ∉ disk b '' R) ∧
      A.Excludes (disk b '' R) T ∧ A.Whole b I J ε ∧ A.backward.Whole (reverseBox b) J I ε := by
  have h₁ : (0:Coordinates) ∈ (reverseBox b).target := by
    refine ⟨mem_univ _,?_⟩
    change reverseLabels.symm 0 ∈ b.target
    rwa [map_zero]
  obtain ⟨a,ha,h⟩ := nonreturn_rectangle hb h₀ hp
  obtain ⟨c,hc,g⟩ := exclude_rectangles hb h₀ hp T
  obtain ⟨f,hf,k⟩ := stable_returns hb h₀ hp he hT
  obtain ⟨v,hv,j⟩ := stable_returns (reverse_adapted hb) h₁ (reverse_nonperiodic hp) he hT
  refine ⟨min (min a c) (min f v),by positivity,?_⟩
  intro r hr hr'
  simp only [le_min_iff] at hr'
  obtain ⟨l,u,d,e,hi,ho,ht,hx,hy⟩ := h r hr hr'.1.1
  refine ⟨l,u,d,e,hi,ho,ht,hx,hy,g r hr hr'.1.2 _ ho,
    k r hr hr'.2.1 _ _ ho isClosed_Icc (convex_Icc _ _) hy,?_⟩
  apply j r hr hr'.2.2 _ _ _ isClosed_Icc (convex_Icc _ _)
  · intro z hz t ht'
    rw [backward_act,reverse_disk,reverse_section]
    exact hx _ ⟨hz.2,hz.1⟩ _ (neg_pos.mpr ht')
  intro z hz
  have hz' := ho (show z.swap ∈ Icc l u ×ˢ Icc d e from ⟨hz.2,hz.1⟩)
  exact ⟨hz'.2,hz'.1⟩

end Flows.Anosov.Flow
