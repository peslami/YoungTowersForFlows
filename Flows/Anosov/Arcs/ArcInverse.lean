module

public import Flows.Anosov.Arcs.ArcClosedProduct
public import Flows.Anosov.Passages.VisitsShifted
public import Flows.Anosov.Passages.PassageLipschitz

/-! # Recovery of the labels and elapsed height -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
open Flows.Anosov.Flow Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {h : ℝ}

section
open Manifold
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
local notation "I₁" => 𝓘(ℝ, ℝ)

/-- All three coordinates on a compact part of the chart. -/
theorem compact_chart (hb : A.Adapted b) {D : Set M} (hc : IsCompact D) (hd : D ⊆ b.source) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ D, ∀ q ∈ D, dist (b p) (b q) ≤ C * dist p q := by
  have h₁ : ContMDiff Iᶜ I₁ 1 (fun z : Coordinates => z.1.1) :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  have h₂ : ContMDiff Iᶜ I₁ 1 (fun z : Coordinates => z.1.2) :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  have h₃ : ContMDiff Iᶜ I₁ 1 (fun z : Coordinates => z.2) :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  obtain ⟨X,_,hx⟩ := Passage.Box.compact_scalar (b := b) A hc hd (h₁.comp_contMDiffOn hb.2.1)
  obtain ⟨Y,_,hy⟩ := Passage.Box.compact_scalar (b := b) A hc hd (h₂.comp_contMDiffOn hb.2.1)
  obtain ⟨T,_,ht⟩ := Passage.Box.compact_scalar (b := b) A hc hd (h₃.comp_contMDiffOn hb.2.1)
  refine ⟨max (max X Y) (max T 1),lt_max_of_lt_right (lt_max_of_lt_right one_pos),?_⟩
  intro p hp q hq
  rw [Prod.dist_eq,Prod.dist_eq,max_mul_of_nonneg _ _ dist_nonneg,
    max_mul_of_nonneg _ _ dist_nonneg,max_mul_of_nonneg _ _ dist_nonneg]
  exact max_le_max (max_le_max (hx _ hp _ hq) (hy _ hp _ hq))
    ((ht _ hp _ hq).trans (le_max_left _ _))

end

/-- Closed range of strong unstable heights. -/
def slab (R : Heights A b) (h : ℝ) := (R.I ×ˢ R.J) ×ˢ Icc (-h) h

theorem slab_data (R : Heights A b) (hi : IsCompact R.I) (hj : IsCompact R.J)
    (ht : MapsTo (shiftHeight (Function.uncurry R.u)) (slab R h) b.target) :
    ContinuousOn (strong R) (slab R h) ∧
    ∀ z ∈ slab R h, strong R z ∈ b.source ∧ b (strong R z) = (z.1,z.2 + R.u z.1.1 z.1.2) := by
  have he : EqOn (strong R) (b.symm ∘ shiftHeight (Function.uncurry R.u)) (slab R h) := by
    intro z hz
    change A.act z.2 (A.act (R.u z.1.1 z.1.2) (disk b z.1)) =
      b.symm (z.1,z.2 + R.u z.1.1 z.1.2)
    rw [R.adapted.2.2.2.1 z.1 (z.2 + R.u z.1.1 z.1.2) (ht hz),A.add]
    rfl
  have hu := (continuous_shifts R (hi.prod hj)).1.mono
    (show slab R h ⊆ (R.I ×ˢ R.J) ×ˢ univ from fun _ hz => ⟨hz.1,mem_univ _⟩)
  refine ⟨(b.symm.continuousOn.comp hu ht).congr he,?_⟩
  intro z hz
  rw [he hz]
  exact ⟨b.map_target (ht hz),b.right_inv (ht hz)⟩

/-- Hölder inverse in strong coordinates. -/
theorem strong_inverse (R : Heights A b) (hi : IsCompact R.I) (hj : IsCompact R.J)
    (ht : MapsTo (shiftHeight (Function.uncurry R.u)) (slab R h) b.target) :
    ∃ B η : ℝ, 0 < B ∧ η ∈ Ioc (0 : ℝ) 1 ∧ ∀ z ∈ slab R h, ∀ w ∈ slab R h,
      dist z w ≤ B * dist (strong R z) (strong R w) ^ η := by
  have hs : IsCompact (slab R h) := (hi.prod hj).prod isCompact_Icc
  obtain ⟨hc,he⟩ := slab_data R hi hj ht
  obtain ⟨C,hC,hc'⟩ := compact_chart R.adapted (hs.image_of_continuousOn hc) (by
    rintro _ ⟨z,hz,rfl⟩
    exact (he _ hz).1)
  obtain ⟨α,K,ha,hK,hk⟩ := holder_origin R (hi.prod hj)
  obtain ⟨f,L,hf,hh⟩ := extend_labels (f := Function.uncurry R.u) hi hj R.first R.second
    ⟨R.a,R.ha⟩ ⟨R.d,R.hd⟩ ha hK.le hk
  let η := min α 1
  have hη : η ∈ Ioc (0 : ℝ) 1 := ⟨lt_min ha one_pos,min_le_right _ _⟩
  have hL := hf.nonneg
  obtain ⟨D,hD,hd⟩ := hs.isBounded.exists_pos_norm_le
  refine ⟨max (D+D) (C + L*C^η),η,by positivity,hη,?_⟩
  intro z hz w hw
  let d := dist (strong R z) (strong R w)
  have h₀ : 0 ≤ d := dist_nonneg
  rcases le_total 1 d with hu|hu
  · exact (dist_le_norm_add_norm _ _).trans ((add_le_add (hd _ hz) (hd _ hw)).trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hu hη.1.le))))
  have hx := hc' _ (mem_image_of_mem _ hz) _ (mem_image_of_mem _ hw)
  rw [(he _ hz).2,(he _ hw).2,Prod.dist_eq] at hx
  have hy : dist z.1 w.1 ≤ C*d := (max_le_iff.mp hx).1
  have hv : |(z.2 + R.u z.1.1 z.1.2) - (w.2 + R.u w.1.1 w.1.2)| ≤ C*d :=
    (max_le_iff.mp hx).2
  have hm : C*d ≤ C*d^η :=
    mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one h₀ hu hη.2) hC.le
  have hn : |R.u z.1.1 z.1.2 - R.u w.1.1 w.1.2| ≤ L*C^η*d^η := by
    have h := hf.variation z.1 w.1
    rw [Real.norm_eq_abs,hh hz.1,hh hw.1] at h
    rw [mul_assoc,← Real.mul_rpow hC.le h₀]
    exact h.trans (mul_le_mul (le_refl L)
      (Real.rpow_le_rpow dist_nonneg hy hη.1.le) (by positivity) hL)
  rw [Prod.dist_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [add_mul]
  refine max_le ((hy.trans hm).trans (le_add_of_nonneg_right (by positivity))) ?_
  rw [Real.dist_eq,show z.2-w.2 = (z.2 + R.u z.1.1 z.1.2 - (w.2 + R.u w.1.1 w.1.2)) -
    (R.u z.1.1 z.1.2 - R.u w.1.1 w.1.2) by ring]
  exact (abs_sub _ _).trans (add_le_add (hv.trans hm) hn)

end Flows.Anosov.Arcs
