module

public import Flows.Anosov.Equilibrium.EquilibriumDirectionPair
public import Flows.Anosov.RelativeMotion.RelativeCoefficients
public import Flows.Anosov.Passages.PassageDiskAtlas

/-! # Regularity of the directional rate -/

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

/-- Direction variation.
Use regularity of the coefficients of the adapted chart. -/
theorem adapted_direction_pair (h : Relative.Coefficients s α C) (hC : 0 ≤ C)
    (hα : 0 ≤ α) (hu : U ∈ s) (hp : p ∈ U.core) :
    ContinuousAt (adaptedDirection A U.b) (U.b p) ∧
    ∀ᶠ u : Coordinates × Coordinates in 𝓝 (U.b p,U.b p),
      ‖adaptedDirection A U.b u.1 - adaptedDirection A U.b u.2‖ ≤ C * ‖u.1-u.2‖^α := by
  have ht := (U.b.symm.continuousAt (U.b.map_source hp.1)).tendsto
  rw [U.b.left_inv hp.1] at ht
  have he : ∀ᶠ z : Coordinates in 𝓝 (U.b p), z.1 ∈ Relative.full U := by
    filter_upwards [ht.eventually (U.open_core.eventually_mem hp),
      U.b.open_target.mem_nhds (U.b.map_source hp.1)] with z hz hz'
    simpa only [U.b.right_inv hz'] using Relative.full_of_core hz
  constructor
  · have hc := U.adapted.continuous_coefficients (I := Relative.labels U) (J := Relative.labels U)
      (fun _ hz => U.outer (Relative.full_outer hz))
    have hf : ContinuousAt (fun z : Coordinates => z.1) (U.b p) := continuousAt_fst
    have hl : Tendsto (fun z : Coordinates => z.1) (𝓝 (U.b p))
        (𝓝[Relative.full U] (U.b p).1) := tendsto_nhdsWithin_iff.mpr ⟨hf,he⟩
    have hg : ContinuousAt (fun z : Coordinates => (A.coefficients U.b).P z.1.1 z.1.2) (U.b p) :=
      Tendsto.comp (hc.first _ (Relative.full_of_core hp)) hl
    exact continuousAt_const.prodMk hg.neg
  filter_upwards [continuousAt_fst.eventually he,continuousAt_snd.eventually he] with u hx hy
  have h₁ := (h U hu _ hx _ hy).1
  have h₂ : dist u.1.1 u.2.1 ≤ dist u.1 u.2 := by rw [Prod.dist_eq (x := u.1)]; exact le_max_left _ _
  rw [dist_eq_norm] at h₂
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg h₂ hα) hC)
  rw [Prod.norm_def]
  exact max_le (by simp [adaptedDirection]; positivity) (by rw [Real.norm_eq_abs]; exact h₃)

/-- Rate variation.
Compare the potential at two nearby labels. -/
theorem coordinate_rate_pair (h : Relative.Coefficients s α C) (hC : 0 ≤ C)
    (hα : 0 ≤ α) (he : α ≤ η) (hη : η ≤ 1) (hu : U ∈ s) (hp : p ∈ U.core)
    (hr : ChartRegular η U.b p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ u : Coordinates × Coordinates in 𝓝 (U.b p,U.b p),
      |potential A (U.b.symm u.1) - potential A (U.b.symm u.2)| ≤ B * ‖u.1-u.2‖^α := by
  obtain ⟨b,hb,hp',hf⟩ := hr
  have hF := Passage.inverse_regular hb U.adapted hp' hp.1 hf (hα.trans he)
  have ht := (U.b.symm.continuousAt (U.b.map_source hp.1)).tendsto
  rw [U.b.left_inv hp.1] at ht
  have hh := ht.eventually (b.open_source.eventually_mem hp')
  have hw := U.b.open_target.eventually_mem (U.b.map_source hp.1)
  have hm := rate_in_chart hb U.adapted hw.self_of_nhds hh.self_of_nhds
  have hc := rate_regular A hb (z := directionInChart A b U.b (U.b p))
    (b.map_source hh.self_of_nhds) hm.2.ne'
  obtain ⟨hg,hg'⟩ := adapted_direction_pair h hC hα hu hp
  obtain ⟨B,hB,g⟩ := scalar_pair hF hα he hη hg hg' hc
  refine ⟨B,hB,?_⟩
  have h₁ := hh.and hw
  filter_upwards [g,continuousAt_fst.eventually h₁,continuousAt_snd.eventually h₁] with u hu hx hy
  rw [(rate_in_chart hb U.adapted hx.2 hx.1).1,(rate_in_chart hb U.adapted hy.2 hy.1).1]
  exact hu

end Flows.Anosov.Flow.Normal
