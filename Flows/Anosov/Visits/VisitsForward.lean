module

public import Flows.Anosov.Visits.VisitsCutoff

/-! # Forward contraction of visits -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open scoped NNReal
variable {K : ℝ≥0} {φ : ℝ → ℝ} {χ : M → ℝ} {x y : M}
    {C H ν s η : ℝ}

/-- Comparison after a time shift.
Use contraction to control the orbit integral independently of its duration. -/
theorem forward_ratio (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hC : 0 ≤ C) (hν : 0 < ν)
    (hd : ∀ t, 0 ≤ t → dist (A.act t x) (A.act t y) ≤ C * exp (-ν*t))
    (hs : 0 ≤ s) (t : ℝ) (ht : 0 ≤ t) :
    |total A F t (A.act s x) - total A F t (A.act s y)| ≤
      B*C^η*(ν*η)⁻¹ * exp (-(ν*η)*s) := by
  have hh : ∀ u ∈ Icc 0 t,
      dist (A.act u (A.act s x)) (A.act u (A.act s y)) ≤
        (C*exp (-ν*s)) * exp (-ν * id u) := by
    intro u hu
    rw [A.add,A.add,mul_assoc,← exp_add,id_eq,show -ν*s + -ν*u = -ν*(u+s) by ring]
    exact hd _ (add_nonneg hu.1 hs)
  refine (Passage.together hF he ht (by positivity) hν (Or.inl rfl) hh).trans_eq ?_
  rw [mul_rpow hC (exp_pos _).le,← exp_mul,show -ν*s*η = -(ν*η)*s by ring]
  ring

/-- Decay of reciprocal differences.
Include points with divergent improper integrals. -/
theorem forward_reciprocal (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hC : 0 ≤ C) (hν : 0 < ν)
    (hd : ∀ t, 0 ≤ t → dist (A.act t x) (A.act t y) ≤ C * exp (-ν*t))
    (hs : 0 ≤ s) :
    max 0 (reciprocal A F (A.act s x) - reciprocal A F (A.act s y)) ≤
      exp B * (B*C^η*(ν*η)⁻¹ * exp (-(ν*η)*s)) := by
  have hb := hF.nonneg
  refine max_le (by positivity) (reciprocal_sub (hF.continuous he) (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) hb (by positivity) ?_)
  intro t ht
  rw [← neg_sub]
  exact (neg_le_abs _).trans (forward_ratio hF he hC hν hd hs t ht)


variable [MeasurableSpace M]

omit [MeasurableSpace M] [ChartedSpace Space M] in
/-- Decay for a Hölder observable.
Raise the distance estimate to the Hölder exponent. -/
theorem holder_decay (h : Framework.HolderControl χ η H) (he : 0 < η) (hC : 0 ≤ C)
    (hd : dist x y ≤ C * exp (-ν*s)) :
    |χ x - χ y| ≤ H*C^η * exp (-(ν*η)*s) := by
  rw [← Real.norm_eq_abs]
  refine (h.variation x y).trans ((mul_le_mul_of_nonneg_left
    (rpow_le_rpow dist_nonneg hd he.le) h.nonneg).trans_eq ?_)
  rw [mul_rpow hC (exp_pos _).le,← exp_mul,show -ν*s*η = -(ν*η)*s by ring,mul_assoc]

/-- Contraction of the modified visits.
Control the change of both factors. -/
theorem Cutoff.forward (h : Cutoff K φ) (hχ : Visit χ)
    (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hC : 0 ≤ C) (hν : 0 < ν)
    (hd : ∀ t, 0 ≤ t → dist (A.act t x) (A.act t y) ≤ C * exp (-ν*t))
    (hs : 0 ≤ s) :
    visits A F χ φ (A.act s x) - visits A F χ φ (A.act s y) ≤
      (H*C^η + K*exp B*(B*C^η*(ν*η)⁻¹)) * exp (-(ν*η)*s) := by
  refine (h.difference hχ A F _ _).trans ?_
  refine (add_le_add (holder_decay hh he hC (hd s hs))
    (mul_le_mul_of_nonneg_left (forward_reciprocal hF he hC hν hd hs) K.coe_nonneg)).trans_eq ?_
  ring


end Flows.Anosov.Visits
