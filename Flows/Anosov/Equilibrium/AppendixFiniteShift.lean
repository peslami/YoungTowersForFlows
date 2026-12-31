module

public import Flows.Anosov.Sections.SectionArcBounds
public import Flows.Anosov.Passages.TransverseOrbitWeight
public import Flows.Anosov.Conformal.AppendixWeights

/-! # Hölder control of the finite shift in the transverse density -/

@[expose] public section
open Set MeasureTheory Real Flows.Framework
noncomputable section
namespace Flows.Anosov.Transverse
variable {M X : Type} [MetricSpace M] [ChartedSpace Space M] [MetricSpace X]
    {U : Set X} {p : X → M} {t : X → ℝ} {φ : M → ℝ} {α β K C T : ℝ}

/-- Spatial variation at bounded times. -/
theorem orbit_space (A : Flow M) (hφ : HolderControl φ α K) (hα : 0 < α ∧ α ≤ 1)
    (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ∀ t : ℝ, |t| ≤ T →
      |Visits.total A φ t x - Visits.total A φ t y| ≤ C * dist x y ^ α := by
  obtain ⟨L,hL,hl⟩ := Records.bounded_times A T
  have hc (x : M) : Continuous (fun t => φ (A.act t x)) :=
    (hφ.continuous hα.1).comp (A.joint.comp (continuous_id.prodMk continuous_const))
  have hb := hφ.nonneg
  have h := hφ.variation
  refine ⟨K*L^α*T,by positivity,?_⟩
  intro x y t ht
  unfold Visits.total
  rw [← intervalIntegral.integral_sub ((hc x).intervalIntegrable _ _)
    ((hc y).intervalIntegrable _ _),← Real.norm_eq_abs]
  have hu (s : ℝ) (hs : s ∈ uIcc 0 t) :
      ‖φ (A.act s x) - φ (A.act s y)‖ ≤ K * L^α * dist x y ^ α := by
    have ha : |s| ≤ T := by
      apply abs_le.mpr
      rw [mem_uIcc] at hs
      rcases hs with hs|hs <;> constructor <;> linarith [hs.1,hs.2,(abs_le.mp ht).1,(abs_le.mp ht).2]
    refine (h _ _).trans ((mul_le_mul_of_nonneg_left
      (rpow_le_rpow dist_nonneg (hl _ ha x y) hα.1.le) hb).trans_eq ?_)
    rw [Real.mul_rpow hL.le dist_nonneg,← mul_assoc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s hs => hu s (uIoc_subset_uIcc hs))).trans ?_
  rw [sub_zero,mul_right_comm _ T]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

/-- Time variation at a fixed point. -/
theorem orbit_time (A : Flow M) (hφ : Continuous φ) (hb : ∀ x, |φ x| ≤ K)
    (x : M) (s t : ℝ) : |Visits.total A φ s x - Visits.total A φ t x| ≤ K * |s-t| := by
  have hh := Visits.total_add A hφ t (s-t) x
  rw [show t+(s-t)=s by ring] at hh
  change |Visits.total A φ s x - Visits.total A φ t x| ≤ _
  rw [hh,add_sub_cancel_left]
  exact Visits.total_bound A hb _ _

/-- Large distances from a uniform bound. -/
theorem change_small {f : X → ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hb : ∀ x ∈ U, |f x| ≤ K)
    (hs : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 1 → |f x - f y| ≤ C * dist x y ^ β) :
    ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ max C (K+K) * dist x y ^ β := by
  intro x hx y hy
  rcases le_total (dist x y) 1 with hd|hd
  · exact (hs x hx y hy hd).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact (abs_sub _ _).trans ((add_le_add (hb _ hx) (hb _ hy)).trans
    ((le_max_right _ _).trans (le_mul_of_one_le_right (hC.trans (le_max_left _ _))
      (one_le_rpow hd hβ))))

/-- Reduction to a common exponent. -/
theorem weight_reduce {f : X → ℝ} (h : Weight U α f) (hβ : 0 ≤ β) (he : β ≤ α) :
    Weight U β f := by
  obtain ⟨a,b,k,ha,hb,hk,hf,hu⟩ := h
  refine ⟨a,b,max k (b+b),ha,hb,hk.trans (le_max_left _ _),hf,
    change_small hβ hk ?_ ?_⟩
  · intro x hx
    rw [abs_of_pos (ha.trans_le (hf x hx).1)]
    exact (hf x hx).2
  intro x hx y hy hd
  exact (hu x hx y hy).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge' dist_nonneg hd hβ he) hk)

/-- Pressure correction on a variable time interval. -/
theorem finite_weight (A : Flow M) (hφ : HolderControl φ α K) (hα : 0 < α ∧ α ≤ 1)
    (hβ : 0 < β ∧ β ≤ 1) (hT : 0 < T) (hC : 0 ≤ C)
    (ht : ∀ x ∈ U, |t x| ≤ T)
    (hu : ∀ x ∈ U, ∀ y ∈ U, |t x - t y| ≤ C * dist x y ^ β)
    (hp : ∀ x ∈ U, ∀ y ∈ U, dist (p x) (p y) ≤ C * dist x y ^ β)
    (P : ℝ) :
    Weight U (β*α) (fun x => exp (A.logCost φ P (t x) (p x))) := by
  obtain ⟨L,hL,hl⟩ := orbit_space A hφ hα hT
  have hc := hφ.continuous hα.1
  have hb := hφ.nonneg
  have h (x : M) := (Real.norm_eq_abs _).symm.trans_le (hφ.bound x)
  let f := fun x => Visits.total A φ (t x) (p x) - t x * P
  have hf (x) (hx : x ∈ U) : |f x| ≤ K*T+T*|P| := by
    refine (abs_sub _ _).trans (add_le_add ((Visits.total_bound A h (t x) (p x)).trans
      (mul_le_mul_of_nonneg_left (ht x hx) hb)) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ht x hx) (abs_nonneg _)
  have hk : 0 ≤ L*C ^ α+K*C+C*|P| := by positivity
  refine exp_weight (hk.trans (le_max_left _ _)) hf
    (change_small (mul_nonneg hβ.1.le hα.1.le) hk hf ?_)
  intro x hx y hy hd
  have h₁ := (hl (p x) (p y) _ (ht x hx)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg (hp x hx y hy) hα.1.le) hL)
  rw [Real.mul_rpow hC (by positivity),← Real.rpow_mul dist_nonneg,← mul_assoc] at h₁
  have hu' := (hu x hx y hy).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge' dist_nonneg hd (mul_nonneg hβ.1.le hα.1.le)
      (mul_le_of_le_one_right hβ.1.le hα.2)) hC)
  have h₂ := (orbit_time A hc h (p y) (t x) (t y)).trans (mul_le_mul_of_nonneg_left hu' hb)
  unfold Flow.logCost
  rw [sub_sub_sub_comm,← sub_mul]
  have h₃ := mul_le_mul_of_nonneg_right hu' (abs_nonneg P)
  rw [← abs_mul] at h₃
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub_le _ (Visits.total A φ (t x) (p y)) _).trans
    (add_le_add h₁ h₂)) h₃).trans_eq ?_)
  ring

end Flows.Anosov.Transverse
