module

public import Flows.Anosov.Equilibrium.EquilibriumDirectionRegular
public import Flows.Anosov.Passages.PassageHorizontal

/-! # Regularity of the geometric potential -/

@[expose] public section
open Set Manifold Filter Bundle MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Flows.Anosov.Flow.Normal
open Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
local notation "Iᵖ" => 𝓘(ℝ, Coordinates × Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {p : M} {x : Coordinates} {t : ℝ}

open Passage
variable {s : Finset (Box A)} {U : Box A} {α η C : ℝ}

/-- Chart estimate.
Bound the coordinate distance on the core. -/
theorem chart_lipschitz (U : Box A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ U.outerBox, ∀ q ∈ U.outerBox,
      ‖U.b p-U.b q‖ ≤ L * dist p q := by
  obtain ⟨K,hK,hk⟩ := Box.horizontal {U} (Finset.singleton_nonempty _)
  have ht : ContMDiff Iᶜ 𝓘(ℝ, ℝ) 1 (fun z : Coordinates => z.2) :=
    contMDiff_iff_contDiff.mpr (by fun_prop)
  obtain ⟨L,hL,hl⟩ := U.scalar (ht.comp_contMDiffOn U.adapted.2.1)
  refine ⟨max K L,le_max_of_le_left hK,?_⟩
  intro p hp q hq
  obtain ⟨h₁,h₂⟩ := hk U (Finset.mem_singleton_self _) p hp q hq
  rw [← dist_eq_norm,Prod.dist_eq,Prod.dist_eq,max_mul_of_nonneg _ _ dist_nonneg]
  exact max_le_max (max_le h₁ h₂) (hl _ hp _ hq)

/-- Local potential estimate.
Use the chart and direction bounds. -/
theorem local_rate_pair (h : Relative.Coefficients s α C) (hC : 0 ≤ C)
    (hα : 0 ≤ α) (he : α ≤ η) (hη : η ≤ 1) (hu : U ∈ s) (hp : p ∈ U.core)
    (hr : ChartRegular η U.b p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ u : M × M in 𝓝 (p,p),
      |potential A u.1 - potential A u.2| ≤ B * dist u.1 u.2 ^ α := by
  obtain ⟨K,hK,hk⟩ := coordinate_rate_pair h hC hα he hη hu hp hr
  obtain ⟨L,hL,hl⟩ := chart_lipschitz U
  have hb := U.b.continuousAt hp.1
  have ht : ContinuousAt (fun u : M × M => (U.b u.1,U.b u.2)) (p,p) :=
    (hb.comp continuousAt_fst).prodMk (hb.comp continuousAt_snd)
  have ho := U.open_core.eventually_mem hp
  refine ⟨K*L^α,by positivity,?_⟩
  filter_upwards [ht.eventually hk,continuousAt_fst.eventually ho,continuousAt_snd.eventually ho]
    with u hu hx hy
  rw [U.b.left_inv hx.1,U.b.left_inv hy.1] at hu
  have hm := hl _ (U.inner_outer (U.core_inner hx)) _ (U.inner_outer (U.core_inner hy))
  apply hu.trans
  rw [mul_assoc,← Real.mul_rpow hL dist_nonneg]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hm hα) hK

/-- Hölder geometric potential.
Pass to the compact manifold. -/
theorem potential_holder (A : Flow M) :
    ∃ α K : ℝ, (0 < α ∧ α ≤ 1) ∧ Framework.HolderControl (potential A) α K := by
  let := A.compact
  obtain ⟨η,hη,hη',_,_,s,hn,hc,hd⟩ := Passage.disk_atlas A
  obtain ⟨C,hC,h⟩ := Relative.coefficients hn hc hd hη hη'.le
  obtain ⟨α,hh,hα,hα'⟩ := (h.and (Ioc_mem_nhdsGT hη)).exists
  have hg (p : M) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ u : M × M in 𝓝 (p,p),
      |potential A u.1 - potential A u.2| ≤ B * dist u.1 u.2 ^ α := by
    obtain ⟨U,hu,hp⟩ := hc p
    exact local_rate_pair hh hC.le hα.le hα' hη'.le hu hp
      (hd _ hu p (U.inner_outer (U.core_inner hp))).regular
  obtain ⟨K,hK⟩ := compact_holder hα hg
  exact ⟨α,K,⟨hα,hα'.trans hη'.le⟩,hK⟩

end Flows.Anosov.Flow.Normal
