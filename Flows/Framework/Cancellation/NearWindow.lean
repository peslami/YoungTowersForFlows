module

public import Flows.Framework.Cancellation.AverageWindow

/-! # Relevant increments at a near maximum of the width -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
variable {Z : Set X} {C η β γ : ℝ}

/-- Window for a large entry difference.
Fix an upper threshold `d` for the exponent `δ`. The uniform mass bound
for the visit measures makes the window independent of the visit
parameter `ε`, the entry profile `v` and the return indices `n,i`. -/
theorem near_window (H : Visits.Family T.F Z T.ν) (hc : 0 ≤ C)
    (he : 0 < η) (he' : η < 1) (hβ : 0 < β) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ {B : Boxes.Data X (ℕ → ι)} {v : X → ℝ → ℝ} {D α t δ δ₁ M₀ : ℝ},
      Boxes.Geometry T.ν V.E.m.snd Z H.densities D α r B → EntryEstimates T v γ C r →
      ∀ ε : Ioc (0 : ℝ) H.δ, ∀ n i : ℕ, 0 < t → δ ≤ d → δ₁ ≤ 1/2 →
      r^(-η+δ) ≤ M₀ →
      (1-δ₁)*M₀ ≤ productHeight (V.visitMeasure H ε) (V.entryDifference B v n i η t) →
      t ∈ Icc (r^(1+β/2)) (r^(1-β/2)) := by
  have hp := sub_pos.mpr he'
  obtain ⟨d,hd,hd'⟩ := exists_between (show 0 < β/2 * min η (1-η) by positivity)
  have hw := V.entry_relevant (ν := T.ν) (μ := V.E.m.snd) (Z := Z)
    (weights := H.densities) (γ := γ) hc (Real.sqrt_nonneg H.C) he he' hβ hd'
  refine ⟨d,hd,?_⟩
  filter_upwards [hw,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
    with r hu hr₀ hr₁
  have hr : 0 < r := hr₀
  have hr' := (show r < 1 from hr₁).le
  intro B v D α t δ δ₁ M₀ h hv ε n i ht hδ hδ₁ hm hy
  have hb : r^(-η+d) ≤ M₀ :=
    (Real.rpow_le_rpow_of_exponent_ge hr hr' (add_le_add le_rfl hδ)).trans hm
  have hmass : Real.sqrt ((V.visitMeasure H ε).real univ) ≤ Real.sqrt H.C :=
    Real.sqrt_le_sqrt (V.weightedBase_visit H ⟨ε,rfl⟩).2
  exact hu h hv hmass n i t ht
    ((mul_le_mul (by linarith : (1:ℝ)/2 ≤ 1-δ₁) hb (by positivity) (by linarith)).trans hy)

end
end Flows.Framework.YoungStructure.Realization
