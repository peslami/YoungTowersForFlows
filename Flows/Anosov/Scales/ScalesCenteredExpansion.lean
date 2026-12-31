module

public import Flows.Anosov.Visits.VisitsInitialArc

/-! # Expanding a centered interval -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {r d x y : ℝ} {γ : ℝ → M}

/-- Prescribed terminal expansion.
Choose the initial width at the given duration. -/
theorem centered_expansion (A : Flow M) (hd : 0 < d) (hr : 0 < r)
    (hc : ContinuousOn γ (Icc (x-d) (x+d))) :
    ∀ᶠ n : ℕ in atTop, ∃ e ∈ Ioc 0 d,
      let I := Icc (x-e) (x+e)
      let w := (x+e)-(x-e)
      Reaches A (γ '' I) w r n ∧ ∀ p ∈ γ '' I, w * A.un n p ≤ r := by
  obtain ⟨_,c,ν,_,_,hC,hν,_,hb⟩ := A.strong_rates
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hν
  filter_upwards [(((tendsto_exp_atTop.comp ht).const_mul_atTop hC).const_mul_atTop
    hd).eventually (eventually_ge_atTop (r/2))] with n hn
  let g := fun z => A.un n (γ z)
  let f := fun t => max (g (x+t)) (g (x-t))
  have hg : ContinuousOn g (Icc (x-d) (x+d)) :=
    (A.factor_continuous A.unstable_line n).comp_continuousOn hc
  have hf : ContinuousOn f (Icc 0 d) := by
    have ha : MapsTo (fun t => x+t) (Icc 0 d) (Icc (x-d) (x+d)) := by
      intro t ht
      constructor <;> dsimp <;> linarith [ht.1,ht.2]
    have hb : MapsTo (fun t => x-t) (Icc 0 d) (Icc (x-d) (x+d)) := by
      intro t ht
      constructor <;> dsimp <;> linarith [ht.1,ht.2]
    exact (hg.comp (continuousOn_const.add continuousOn_id) ha).sup
      (hg.comp (continuousOn_const.sub continuousOn_id) hb)
  have h₁ : r/2 ≤ (d-0)*f 0 := by
    simp only [f,sub_zero,add_zero,max_self]
    exact hn.trans (mul_le_mul_of_nonneg_left (hb n (γ x)).1 hd.le)
  obtain ⟨e,he,hs,u,hu,hh⟩ := width_contact hd (half_pos hr) hf
    (fun _ _ => lt_max_of_lt_left (A.factor_pos A.unstable_line _ _)) h₁
  simp only [sub_zero] at hs hh
  have hj : x-e < x+e := by linarith [he.1]
  refine ⟨e,he,?_,?_⟩
  · have h₂ : ∃ v ∈ Icc (x-e) (x+e), f u = g v := by
      rcases le_total (g (x+u)) (g (x-u)) with hle|hle
      · exact ⟨x-u,⟨by linarith [hu.2],by linarith [hu.1,he.1]⟩,max_eq_right hle⟩
      exact ⟨x+u,⟨by linarith [hu.1,he.1],by linarith [hu.2]⟩,max_eq_left hle⟩
    obtain ⟨v,hv,hv'⟩ := h₂
    refine ⟨_,mem_image_of_mem _ hv,?_⟩
    rw [abs_of_pos (sub_pos.mpr hj)]
    change r ≤ (x+e-(x-e))*g v
    rw [← hv']
    linarith
  rintro _ ⟨v,hv,rfl⟩
  have h₃ : e*g v ≤ r/2 := by
    rcases le_total x v with hle|hle
    · have h₄ := hs (v-x) ⟨sub_nonneg.mpr hle,by linarith [hv.2]⟩
      exact (mul_le_mul_of_nonneg_left (show g v ≤ f (v-x) by
        unfold f; rw [show x+(v-x) = v by ring]; exact le_max_left _ _) he.1.le).trans h₄
    have h₄ := hs (x-v) ⟨sub_nonneg.mpr hle,by linarith [hv.1]⟩
    exact (mul_le_mul_of_nonneg_left (show g v ≤ f (x-v) by
      unfold f; rw [sub_sub_cancel]; exact le_max_right _ _) he.1.le).trans h₄
  change (x+e-(x-e))*g v ≤ r
  linarith

end Flows.Anosov.Scales
