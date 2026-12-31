module

public import Flows.Anosov.Visits.VisitsExcess

/-! # Visit comparison for backward contraction -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open scoped NNReal
variable {x y : M} {T u η ν C H : ℝ} {K : ℝ≥0} {φ : ℝ → ℝ} {χ : M → ℝ}

/-- Integrated excess.
Integrate the exponentially small variation backwards from the endpoint. -/
theorem backward_excess (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hx : improper A F x ≠ ∞) (hy : improper A F y ≠ ∞)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hν : 0 < ν)
    (hd : ∀ s ∈ Icc 0 T, dist (A.act s x) (A.act s y) ≤ C*exp (-ν*(T-s))) :
    (∫ s in (0:ℝ)..T, max 0 (reciprocal A F (A.act s x) - reciprocal A F (A.act s y))) ≤
      B + log⁺ (improper A F (A.act T y)).toReal + B*C^η * (ν*η)⁻¹ := by
  have hb := hF.nonneg
  have hc := hF.continuous he
  refine (excess (g := fun s => B*C^η * exp (-(ν*η)*(T-s))) hc (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) hb hx hy
    hT (by fun_prop)
      (fun s hs => holder_decay hF he hC (hd s hs))).trans ?_
  refine add_le_add (log_cost hc (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) hb ((finite_shift A hc (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) T x).mpr hx) _) ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (Passage.tails (mul_pos hν he) (Or.inr rfl)) (by positivity)

variable [MeasurableSpace M] [BorelSpace M]

/-- Comparison on initial intervals.
Extend only the nonnegative majorants to the whole segment. -/
theorem Cutoff.backward (h : Cutoff K φ) (hχ : Visit χ)
    (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hx : improper A F x ≠ ∞) (hy : improper A F y ≠ ∞)
    (hu : 0 ≤ u) (ht : u ≤ T) (hC : 0 ≤ C) (hν : 0 < ν)
    (hd : ∀ s ∈ Icc 0 T, dist (A.act s x) (A.act s y) ≤ C*exp (-ν*(T-s))) :
    total A (visits A F χ φ) u x - total A (visits A F χ φ) u y ≤
      H*C^η * (ν*η)⁻¹ +
        K*(B + log⁺ (improper A F (A.act T y)).toReal + B*C^η * (ν*η)⁻¹) := by
  have hT := hu.trans ht
  have hH := hh.nonneg
  have hf := hF.continuous he
  have hb := hF.nonneg
  have hV := (h.visit hχ A hf).integrable A
  let f := fun s => H*C^η * exp (-(ν*η)*(T-s))
  let g := fun s => max 0 (reciprocal A F (A.act s x) - reciprocal A F (A.act s y))
  have hi : IntervalIntegrable f volume 0 T := (show Continuous f by unfold f; fun_prop).intervalIntegrable _ _
  have hg : ContinuousOn g (Ici 0) := (continuousOn_const (c := (0:ℝ))).sup
    ((finite_reciprocal hf (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) hb hx).sub (finite_reciprocal hf (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) hb hy))
  have hj : IntervalIntegrable g volume 0 T :=
    (hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have hm := hi.add (hj.const_mul (K:ℝ))
  rw [total,total,← intervalIntegral.integral_sub (hV x _ _) (hV y _ _)]
  have hu' : IntervalIntegrable (fun s => f s + K*g s) volume 0 u := by
    apply hm.mono_set
    rw [uIcc_of_le hu,uIcc_of_le hT]
    exact Icc_subset_Icc_right ht
  refine (intervalIntegral.integral_mono_on hu ((hV x _ _).sub (hV y _ _)) hu' ?_).trans ?_
  · intro s hs
    exact (h.difference hχ A F _ _).trans
      (add_le_add_left (holder_decay hh he hC (hd _ ⟨hs.1,hs.2.trans ht⟩)) _)
  refine (intervalIntegral.integral_mono_interval le_rfl hu ht
    (ae_of_all _ fun s => show 0 ≤ f s + K*g s by unfold f g; positivity) hm).trans ?_
  rw [intervalIntegral.integral_add hi (hj.const_mul (K:ℝ)),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    (backward_excess hF he hx hy hT hC hν hd) K.coe_nonneg)
  exact mul_le_mul_of_nonneg_left (Passage.tails (mul_pos hν he) (Or.inr rfl)) (by positivity)


end Flows.Anosov.Visits
