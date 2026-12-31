module

public import Flows.Anosov.Conformal.AppendixLimits

/-! # Continuity of the weight and distortion along the past -/

@[expose] public section
open Set Filter MeasureTheory Real Function Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
    {φ : M → ℝ} {α K a R P σ τ t : ℝ} {p q z : M}

/-- Variable elapsed time. Vary the starting point and
the endpoint of the signed interval together. -/
theorem logCost_continuous {X : Type*} [TopologicalSpace X] {f : X → M} {s : X → ℝ}
    (hφ : Continuous φ) (hf : Continuous f) (hs : Continuous s) (P : ℝ) :
    Continuous (fun x => A.logCost φ P (s x) (f x)) := by
  refine Continuous.sub ?_ (hs.mul continuous_const)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x b => φ (A.act b (f x)))
    (hφ.comp (A.joint.comp (continuous_snd.prodMk (hf.comp continuous_fst)))) hs

/-- Continuity under uniform tracking. The same integrable
majorant works on the whole parameter space. -/
theorem omega_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f g : X → M} {s : X → ℝ} (hφ : HolderControl φ α K) (hα : 0 < α)
    (ha : 0 < a) (hR : 0 ≤ R) (hf : Continuous f) (hg : Continuous g)
    (hs : Continuous s) (h : ∀ x, A.Tracks (f x) (g x) (s x) a R) (P : ℝ) :
    Continuous (fun x => A.omegaPlus φ P (f x) (g x) (s x)) := by
  refine Continuous.sub ?_ (A.logCost_continuous (hφ.continuous hα) hf hs P)
  refine continuous_of_dominated (F := fun x => A.weakGap φ (f x) (g x) (s x))
    (fun x => ((h x).integrable hφ hα ha hR).aestronglyMeasurable) ?_
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (mul_pos ha hα)) 0).const_mul (K*R^α)) ?_
  · intro x
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    rw [Real.norm_eq_abs]
    exact (h x).gap_bound hφ hα hR (le_of_lt hb)
  · exact Eventually.of_forall fun b =>
      ((hφ.continuous hα).comp (A.joint.comp (continuous_const.prodMk hg))).sub
        ((hφ.continuous hα).comp (A.joint.comp ((continuous_const.add hs).prodMk hf)))

/-- Integrated distortion. For a pair contracting forward,
integrate the bound up to the given elapsed time. -/
theorem total_distortion (h : A.Tracks p q 0 a R) (hφ : HolderControl φ α K)
    (hα : 0 < α) (ha : 0 < a) (hR : 0 ≤ R) (ht : 0 ≤ t) :
    |Visits.total A φ t p - Visits.total A φ t q| ≤ K / (a*α) * R^α := by
  have he := A.cost_difference (hφ.continuous hα) 0 p q 0 t
  simp [logCost, show Visits.total A φ 0 p = 0 by simp [Visits.total]] at he
  rw [abs_sub_comm, he, intervalIntegral.integral_of_le ht, ← Real.norm_eq_abs]
  have hr := neg_neg_of_pos (mul_pos ha hα)
  have hi : IntegrableOn (fun b : ℝ => K*R^α*exp (-(a*α)*b)) (Ioi 0) := (integrableOn_exp_mul_Ioi hr 0).const_mul (K*R^α)
  have hs : Ioc 0 t ⊆ Ioi (0:ℝ) := fun _ hx => hx.1
  refine (norm_integral_le_of_norm_le (hi.mono_set hs) ?_).trans
    ((setIntegral_mono_set hi ?_ (Eventually.of_forall hs)).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
    rw [Real.norm_eq_abs]
    exact h.gap_bound hφ hα hR (le_of_lt hb.1)
  · have hk := hφ.nonneg
    exact Eventually.of_forall fun b => show 0 ≤ K * R^α * exp (-(a*α)*b) by positivity
  · rw [integral_const_mul, integral_exp_mul_Ioi hr, mul_zero, exp_zero, neg_div_neg_eq]
    ring

/-- Terminal distance estimate. The backward contraction
bound R at the terminal pair controls the entire original interval. -/
theorem terminal_distortion (h : A.backward.Tracks (A.act t p) (A.act t q) 0 a R)
    (hφ : HolderControl φ α K) (hα : 0 < α) (ha : 0 < a) (hR : 0 ≤ R) (ht : 0 ≤ t) :
    |Visits.total A φ t p - Visits.total A φ t q| ≤ K / (a*α) * R^α := by
  have he (x : M) : Visits.total A.backward φ t (A.act t x) = Visits.total A φ t x := by
    have h₁ := A.logCost_backward φ 0 t (A.act t x)
    have h₂ := Visits.total_add A (hφ.continuous hα) t (-t) x
    simp [logCost] at h₁
    simp [show Visits.total A φ 0 x = 0 by simp [Visits.total]] at h₂
    linarith only [h₁,h₂]
  simpa only [he] using A.backward.total_distortion h hφ hα ha hR ht

end Flows.Anosov.Flow
