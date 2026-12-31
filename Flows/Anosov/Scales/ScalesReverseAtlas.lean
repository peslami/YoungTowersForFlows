module

public import Flows.Anosov.Scales.ScalesExchangeMeasured

/-! # Common regularity after reversal -/

@[expose] public section
open Set Metric Manifold Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Flow.Normal Passage Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b d : Chart M} {p : M} {η : ℝ}
variable {β : ℝ}

/-- Lower derivative exponent.
Restrict the estimate to small distances. -/
theorem derivative_smaller {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : HolderDerivative η f x) (hβ : 0 ≤ β) (hh : β ≤ η) :
    HolderDerivative β f x := by
  obtain ⟨hd,C,hC,hc⟩ := hf
  refine ⟨hd,C,hC,?_⟩
  filter_upwards [hc, HolderDerivative.short_pairs x] with p hp he
  exact hp.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) he hβ hh) hC)

/-- Disk regularity.
Retain the same smooth chart at a smaller exponent. -/
theorem disk_smaller (h : DiskAt A η d p) (hβ : 0 ≤ β) (hh : β ≤ η) :
    DiskAt A β d p := by
  obtain ⟨b,t,J,hb,ha,hf,hJ,hg⟩ := h
  exact ⟨b,t,J,hb,ha,derivative_smaller hf hβ hh,⟨hJ.1,derivative_smaller hJ.2 hβ hh⟩,hg⟩

/-- Line regularity.
Use the uniform bound at large distances. -/
theorem line_smaller {L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
    (h : RegularLine A L K η) (hβ : 0 ≤ β) (hh : β ≤ η) :
    RegularLine A L K β := by
  obtain ⟨ι,hi,H,C,D,hC,hD,h⟩ := h
  refine ⟨ι,hi,H,C,max D (C+C),hC,hD.trans (le_max_left _ _),?_⟩
  intro i x hx f
  refine ⟨(h i x hx).1,?_⟩
  intro y hy
  rcases le_total ‖x-y‖ 1 with hr|hr
  · exact ((h i x hx).2 y hy).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hr hβ hh)
      (Real.rpow_nonneg (norm_nonneg _) _) (hD.trans (le_max_left _ _)))
  exact (norm_sub_le _ _).trans ((add_le_add (h i x hx).1.2 (h i y hy).1.2).trans
    ((le_max_right _ _).trans (le_mul_of_one_le_right (hD.trans (le_max_left _ _))
      (Real.one_le_rpow hr hβ))))

/-- Reversed atlas.
Choose a common exponent for reversed disks and invariant lines. -/
theorem regular_reverse (s : Finset (Box A)) (he : 0 < η) (he' : η ≤ 1)
    (hc : ∀ p : M, ∃ U ∈ s, p ∈ U.core)
    (hd : ∀ U ∈ s, ∀ p ∈ U.outerBox, DiskAt A η U.b p) :
    ∃ t : Finset (Box A.backward), (∀ U ∈ s, exchange U ∈ t) ∧
    (∀ p : M, ∃ W ∈ t, p ∈ W.core) ∧
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      RegularLine A.backward A.backward.unstable A.backward.stable β ∧
      RegularLine A.backward A.backward.stable A.backward.unstable β ∧
      ∀ W ∈ t, ∀ p ∈ W.outerBox, DiskAt A.backward β W.b p := by
  classical
  obtain ⟨γ,hγ,hγ',hu,hs⟩ := regular_lines A.backward
  have hb := lt_min he hγ
  refine ⟨s.image exchange,fun _ h => Finset.mem_image_of_mem _ h,?_,
    min η γ,hb,(min_le_right _ _).trans_lt hγ',
    line_smaller hu hb.le (min_le_right _ _),line_smaller hs hb.le (min_le_right _ _),?_⟩
  · intro p
    obtain ⟨U,hU,hp⟩ := hc p
    exact ⟨exchange U,Finset.mem_image_of_mem _ hU,(exchange_regions U).1.symm ▸ hp⟩
  intro W hW p hp
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hW
  exact disk_smaller (exchange_regular U (hd U hU) he.le he' _ hp) hb.le (min_le_left _ _)

end Flows.Anosov.Scales
