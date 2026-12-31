module

public import Flows.Anosov.Visits.VisitsThrough

/-! # Choice of terminal scale -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

variable {x y : M} {η C ν t D : ℝ}

/-- Threshold for pullbacks.
Choose the terminal radius before imposing a bound on the terminal integral. -/
theorem arc_threshold (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hν : 0 < ν) (hx : improper A F x ≠ ∞) (hd : (improper A F x).toReal < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K → ∀ᶠ n : ℕ in atTop, ∀ y : M,
      (∀ s ∈ Icc (0:ℝ) n, dist (A.act s y) (A.act s x) ≤ C*exp (-ν*(n-s))) →
      improper A F (A.act n y) ≤ ENNReal.ofReal K →
      improper A F y ≤ ENNReal.ofReal D := by
  let b := (improper A F x).toReal
  let f := fun c : ℝ => exp (B*c^η*(ν*η)⁻¹) * (b+c)
  have hc : Continuous f := by unfold f; fun_prop (disch := positivity)
  have h₀ : f 0 < D := by simpa [f,b,Real.zero_rpow he.ne'] using hd
  obtain ⟨C,hC,h⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin) |>.and
    ((hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually (gt_mem_nhds h₀))).exists
  refine ⟨C,hC,fun K hK => ?_⟩
  have hv := vanishing_term (hF.continuous he) (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) hx
  have hw := (hv.mul_const K).eventually (gt_mem_nhds (show 0*K < C by simpa using hC))
  filter_upwards [hw] with n hn y hdist hterm
  refine (through_arc hF he (Nat.cast_nonneg n) hC.le hν hdist).trans ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h.le)
  unfold f
  rw [ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_add (show 0 ≤ b from ENNReal.toReal_nonneg) hC.le,
    show ENNReal.ofReal b = improper A F x from ENNReal.ofReal_toReal hx]
  exact mul_le_mul_right (add_le_add_right ((mul_le_mul_right hterm _).trans
    (by rw [← ENNReal.ofReal_mul (exp_pos _).le]; exact ENNReal.ofReal_le_ofReal hn.le)) _) _

end Flows.Anosov.Visits
