module

public import Flows.Anosov.Pressure.PlaqueReverseSum

/-! # Comparing growth rates for opposite time directions -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

open Visits
variable {Q b u n : ℝ} {G : LeafDistance A.backward ℝ a}

/-- One-sided comparison of growth rates.
A larger reversed rate would force the forward sums to be unbounded
along a sequence of durations coming from just one reversed arc. -/
theorem order_rates (ht : A.Transitive) (ha : 0 < a)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ p, A.backward.un (-t) p ≤ exp (-a*t))
    (hf : HolderControl φ α K) (hα : 0 < α) :
    ∃ δ > 0, ∀ r ∈ Ioo (0:ℝ) δ, ∀ P Q : ℝ,
      Normalized {D : LeafDistance A ℝ a | D.UnitLine} φ P r →
      Normalized {G : LeafDistance A.backward ℝ a | G.UnitLine} φ Q r → Q ≤ P := by
  obtain ⟨δ,hδ,h⟩ := crossing_scale A.backward a
  refine ⟨δ,hδ,?_⟩
  rintro r hr P Q ⟨B,_,hB,_,hb,_⟩ ⟨_,c,_,hc,_,hl⟩
  obtain ⟨G,hG⟩ := lines_nonempty A.backward hs
  obtain ⟨J,B',hB',hJ⟩ := reverse_sum ht (fun _ hD => hD) (translated_lines hu)
    (lines_nonempty A hu) ha hf hα hr.1 (h r hr G hG) hb hB Q
  by_contra! hp
  obtain ⟨t,ht',F,hF,hsep,hc'⟩ := hl G hG 0 (max 0 ((log (B'/c)+J+1)/(Q-P)))
  have hw := (mul_le_mul_of_nonneg_left hc' (exp_pos _).le).trans
    (hJ t ((le_max_left _ _).trans ht') 0 F hF hsep)
  have hh := (div_le_iff₀ (sub_pos.mpr hp)).mp ((le_max_right _ _).trans ht')
  have he := (le_log_iff_exp_le (div_pos hB' hc)).mpr ((le_div_iff₀ hc).mpr hw)
  linarith only [hh,he]


end Flows.Anosov.Flow.LeafDistance
