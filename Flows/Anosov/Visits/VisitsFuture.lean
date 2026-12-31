module

public import Flows.Anosov.Visits.VisitsGlobal
public import Flows.Anosov.Passages.VisitsThicken

/-! # Future orbit integrals on an unstable arc -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Transverse Metric
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {b : Chart M}
    {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ} {H : ℝ × ℝ → ℝ}
    {c C α : ℝ} {z : ℝ × ℝ} {r : ℝ}
    [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure μ]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Shifted height.
Read the original chart after moving the time origin. -/
theorem read_shift (R : Heights A b) {w : Coordinates}
    (h : shiftHeight (Function.uncurry R.u) w ∈ b.target) :
    b.symm (shiftHeight (Function.uncurry R.u) w) = strong R w := by
  rw [shiftHeight,R.adapted.2.2.2.1 _ _ h,strong,Heights.oU,A.add]
  rfl

/-- Uniform comparison with the ambient integral.
Thicken along a stable interval and a time interval with a constant independent of time and exponent. -/
theorem arc_future (R : Heights A b) (h : InBox μ b m)
    (hd : Density m ν σ R.I R.J H c C) (N : Heights.Neighborhood A b z r)
    (ha : 0 < α) (hF : Framework.HolderControl F α B) :
    ∃ K : ℝ, 0 < K ∧ ∀ ρ ∈ Ioc (0:ℝ) 1, ∀ t, 0 ≤ t →
    ∀ Q ⊆ R.I, ∀ V ⊆ R.J, ∀ T : Set ℝ, MeasurableSet Q → MeasurableSet V →
    MeasurableSet T → ν Q ≠ 0 → Q ×ˢ V ⊆ ball z N.ρ →
    MapsTo (shiftHeight (Function.uncurry R.u)) ((Q ×ˢ V) ×ˢ T) b.target →
    ∀ y ∈ V, ∀ s ∈ T,
      ENNReal.ofReal c * ν Q * σ V * volume T *
        (∫⁻ p, ENNReal.ofReal (future A F ρ t p)
           ∂arcMeasure ν Q (fun x => strong R ((x,y),s))) ≤
      ENNReal.ofReal K * ENNReal.ofReal (moment A μ F ρ t) := by
  let D := b.target ∩ Prod.fst ⁻¹' ball z N.ρ
  obtain ⟨K,hk,hv⟩ := variation hF ha R.adapted N
    (show D ⊆ b.target from inter_subset_left) (fun _ h => h.2)
  refine ⟨K,hk,?_⟩
  intro ρ hr t ht Q hQ V hV T hq hh hT hp hs hz y hy s hs'
  obtain ⟨g,hg,he⟩ := strong_extension R
  have hm : AEMeasurable (fun x => strong R ((x,y),s)) (ν.restrict Q) := by
    have hm' : Measurable (fun x => g ((x,y),s)) :=
      hg.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
    apply hm'.aemeasurable.congr
    filter_upwards [ae_restrict_mem hq] with x hx
    exact he ⟨⟨hQ hx,hV hy⟩,mem_univ _⟩
  have hf : Measurable (future A F ρ t) :=
    (continuous_const.mul (total_continuous A (hF.continuous ha) t)).rexp.measurable
  refine le_trans (thicken R h hd hQ hV hq hh hT hp hz hm hf.ennreal_ofReal
    (K := ENNReal.ofReal K) ?_) ?_
  · intro w hw
    let a : Coordinates := ((w.1.1,y),s)
    have ha' : a ∈ (Q ×ˢ V) ×ˢ T := ⟨⟨hw.1.1,hy⟩,hs'⟩
    have hv' := hv ρ hr 0 le_rfl t ht _ ⟨hz ha',hs ha'.1⟩ _ ⟨hz hw,hs hw.1⟩
    have hb := hv'.2 rfl
    rw [read_shift R (hz ha'),read_shift R (hz hw)] at hb
    rw [← ENNReal.ofReal_mul hk.le]
    exact ENNReal.ofReal_le_ofReal hb
  refine mul_le_mul_right ?_ _
  refine (lintegral_mono' Measure.restrict_le_self (le_refl _)).trans_eq ?_
  exact (ofReal_integral_eq_lintegral_ofReal (moment_integrable A (hF.continuous ha) ρ t)
    (ae_of_all _ fun _ => (exp_pos _).le)).symm


end Flows.Anosov.Visits
