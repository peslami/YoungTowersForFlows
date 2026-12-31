module

public import Flows.Anosov.Sections.SectionContraction

/-! # Exclusions on a contracting rectangle -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}

variable {I J : Set ℝ} {x y u w ε ρ T : ℝ}

/-- Two directions of exclusion on the same section. -/
theorem Excludes.reverse {R : Set M} (h : A.Excludes R T) :
    A.backward.Excludes R T := by
  intro p hp t ht hm
  apply h _ hm t ht
  rwa [backward_act,A.add,add_neg_cancel,A.zero]

/-- Reverse a visit and exchange its two coordinates. -/
theorem Link.reverse (h : A.Link b I J x y u w)
    (hx : x ∈ I) (hy : y ∈ J) (hu : u ∈ I) (hw : w ∈ J) :
    A.backward.Link (reverseBox b) J I w u y x := by
  obtain ⟨t,ht,he⟩ := h
  have hp := mem_image_of_mem (disk b) (show (x,y) ∈ I ×ˢ J from ⟨hx,hy⟩)
  have hq := mem_image_of_mem (disk b) (show (u,w) ∈ I ×ˢ J from ⟨hu,hw⟩)
  refine ⟨t,?_,?_⟩
  · rw [reverse_section,reverse_disk]
    exact (first_reverse hp hq he).mp ht
  rw [reverse_disk,reverse_disk,backward_act]
  change A.act (-t) (disk b (u,w)) = disk b (x,y)
  rw [← he,A.add,neg_add_cancel,A.zero]

/-- The two contractions in Lemma 16.2.
Fix any actual visit. The two functions act on the entire closed
label intervals. Both Lipschitz bounds have the chosen coefficient. -/
theorem TwoSided.contract_strip {a d : ℝ} (h : A.TwoSided b (Icc a d) J ε)
    (hf : A.Shrinks b (Icc a d) J ρ)
    (hg : A.backward.Shrinks (reverseBox b) J (Icc a d) ρ)
    (had : a < d) (hx : x ∈ Icc a d) (hy : y ∈ J) (hu : u ∈ Icc a d) (hw : w ∈ J)
    (h₁ : A.Link b (Icc a d) J x y u w) :
    ∃ B Y : ℝ → ℝ, B u = x ∧ Y y = w ∧
      MapsTo B (Icc a d) (interior (Icc a d)) ∧ MapsTo Y J (interior J) ∧
      (∀ z ∈ Icc a d, ∀ v ∈ J, A.Link b (Icc a d) J (B z) v z (Y v)) ∧
      (∀ z ∈ Icc a d, ∀ t ∈ Icc a d, |B z - B t| ≤ ρ * |z-t|) ∧
      (∀ v ∈ J, ∀ t ∈ J, |Y v - Y t| ≤ ρ * |v-t|) := by
  obtain ⟨B,Y,_,_,hB,hY,hB',hY',hk⟩ := h.strip had hx hy hu hw h₁
  refine ⟨B,Y,hB,hY,hB',hY',hk,?_,?_⟩
  · have he (z) (hz : z ∈ Icc a d) := (hk z hz y hy).reverse
      (interior_subset (hB' hz)) hy hz (interior_subset (hY' hy))
    intro z hz t ht
    simpa only [Real.dist_eq] using hg _ (interior_subset (hY' hy)) _ hz _ ht _ hy
      _ (interior_subset (hB' hz)) _ (interior_subset (hB' ht)) (he z hz) (he t ht)
  intro v hv t ht
  simpa only [Real.dist_eq] using hf _ (interior_subset (hB' hu)) _ hv _ ht _ hu
    _ (interior_subset (hY' hv)) _ (interior_subset (hY' ht)) (hk u hu v hv) (hk u hu t ht)

/-- Small rectangles with contracting whole returns.
For each required contraction and lower time bound, one tolerance
works simultaneously in both directions. This is the disk part of
Lemma 16.2, before the choice of strong origins. -/
theorem contracting_rectangle (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target)
    (hp : ∀ t, 0 < t → A.act t (disk b 0) ≠ disk b 0)
    (hρ : 0 < ρ) (T : ℝ) :
    ∃ ε > 0, ∃ a > 0, ∀ r : ℝ, 0 < r → r ≤ a → ∃ l u d e : ℝ,
      let I := Icc l u
      let J := Icc d e
      let R := I ×ˢ J
      Icc (-r) r ×ˢ Icc (-r) r ⊆ R ∧ R ⊆ Icc (-2*r) (2*r) ×ˢ Icc (-2*r) (2*r) ∧
      (∀ z ∈ frontier I ×ˢ J, ∀ t : ℝ, 0 < t → A.act t (disk b z) ∉ disk b '' R) ∧
      (∀ z ∈ I ×ˢ frontier J, ∀ t : ℝ, t < 0 → A.act t (disk b z) ∉ disk b '' R) ∧
      A.Excludes (disk b '' R) T ∧ A.TwoSided b I J ε ∧
      A.Shrinks b I J ρ ∧ A.backward.Shrinks (reverseBox b) J I ρ := by
  have h₁ : (0:Coordinates) ∈ (reverseBox b).target := by
    refine ⟨mem_univ _,?_⟩
    change reverseLabels.symm 0 ∈ b.target
    rwa [map_zero]
  obtain ⟨d,hd,t,ht⟩ := shrinks_near hb h₀ hρ
  obtain ⟨f,hf,s,hs⟩ := shrinks_near (reverse_adapted hb) h₁ hρ
  let ε := min d f
  let L := max (2*ε) (max T (max t s))
  have he : 0 < ε := lt_min hd hf
  obtain ⟨c,hc,h⟩ := both_returns hb h₀ hp he (show 2*ε ≤ L from le_max_left _ _)
  refine ⟨ε,he,min c ε,lt_min hc he,?_⟩
  intro r hr hr'
  obtain ⟨l,u,m,n,hi,ho,hm,hx,hy,hg,hf',hb'⟩ := h r hr (le_min_iff.mp hr').1
  have hbound (a : ℝ) (ha : a ≤ L) :
      A.Excludes (disk b '' (Icc l u ×ˢ Icc m n)) a :=
    fun _ hp' _ hv => hg _ hp' _ ⟨hv.1,hv.2.trans ha⟩
  have hT : max T (max t s) ≤ L := le_max_right _ _
  have hts : max t s ≤ L := (le_max_right _ _).trans hT
  have hrε := (le_min_iff.mp hr').2
  have hd' : ε ≤ d := min_le_left _ _
  have hf'' : ε ≤ f := min_le_right _ _
  refine ⟨l,u,m,n,hi,ho,hx,hy,hbound T ((le_max_left _ _).trans hT),⟨hm,hf',hb'⟩,
    ht r hr (hrε.trans hd') ε hd' _ _ ho (hbound t ((le_max_left _ _).trans hts)) hf',?_⟩
  refine hs r hr (hrε.trans hf'') ε hf'' _ _ ?_ ?_ hb'
  · intro z hz
    have hz' := ho (show z.swap ∈ Icc l u ×ˢ Icc m n from ⟨hz.2,hz.1⟩)
    exact ⟨hz'.2,hz'.1⟩
  rw [reverse_section]
  exact (hbound s ((le_max_right _ _).trans hts)).reverse

end Flows.Anosov.Flow
