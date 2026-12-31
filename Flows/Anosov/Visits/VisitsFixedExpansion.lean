module

public import Flows.Anosov.Visits.VisitsWidthContact
public import Flows.Anosov.RelativeMotion.RelativeTerminalWidth

/-! # Unstable expansion at prescribed times -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a b r x y : ℝ} {U : Box A} {J : Set ℝ} {γ : ℝ → M}

/-- Expansion at all large integer times.
Use the first contact with a fixed positive expansion scale. -/
theorem fixed_expansion (A : Flow M) (h : ContinuousOn γ (Icc a b)) (hab : a < b)
    (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, ∃ d ∈ Ioc a b,
    Reaches A (γ '' Icc a d) (d-a) r n ∧ ∀ p ∈ γ '' Icc a d, (d-a) * A.un n p ≤ r := by
  obtain ⟨_,c,ν,_,_,hc,hν,_,hb⟩ := A.strong_rates
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hν
  filter_upwards [(((tendsto_exp_atTop.comp ht).const_mul_atTop hc).const_mul_atTop
    (sub_pos.mpr hab)).eventually (eventually_ge_atTop r)] with n hn
  have hf : ContinuousOn (fun z => A.un n (γ z)) (Icc a b) :=
    (A.factor_continuous A.unstable_line n).comp_continuousOn h
  obtain ⟨d,hd,hs,u,hu,he⟩ := width_contact hab hr hf
    (fun _ _ => A.factor_pos A.unstable_line _ _)
    (hn.trans (mul_le_mul_of_nonneg_left (hb n (γ a)).1 (sub_nonneg.mpr hab.le)))
  refine ⟨d,hd,⟨_,mem_image_of_mem _ hu,?_⟩,?_⟩
  · rw [abs_of_pos (sub_pos.mpr hd.1),he]
  rintro _ ⟨w,hw,rfl⟩
  exact hs w hw

end Flows.Anosov.Visits
