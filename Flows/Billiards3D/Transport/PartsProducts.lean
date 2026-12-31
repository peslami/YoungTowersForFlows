import Flows.Billiards3D.Transport.PartsScale
import Flows.Billiards3D.Rotation.RotationVariation

/-! # Geometric bounds for products along a common inverse chart -/

open Billiard3D MeasureTheory Set
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Chart

variable {P : Params} {C A e r : ℝ} {k : ℕ} {u : E2}
  {N : ℕ → E2 → E3 →L[ℝ] E3} {Z : E2 → E3}

/-- Vector. -/
def vector (N : ℕ → E2 → E3 →L[ℝ] E3) (Z : E2 → E3) : ℕ → E2 → E3
  | 0 => Z
  | k+1 => fun x => N k x (vector N Z k x)

/-- Derivative step. -/
theorem derivative_step {M : E2 → E3 →L[ℝ] E3}
    (hm : DifferentiableAt ℝ M u) (hz : DifferentiableAt ℝ Z u) :
    ‖fderiv ℝ (fun x => M x (Z x)) u‖ ≤
      ‖M u‖*‖fderiv ℝ Z u‖ + ‖fderiv ℝ M u‖*‖Z u‖ := by
  rw [(hm.hasFDerivAt.clm_apply hz.hasFDerivAt).fderiv]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
    (by simpa using (fderiv ℝ M u).flip.le_opNorm (Z u)))
/-- Product. -/
theorem product (hr : 0 < r) (hz : DifferentiableAt ℝ Z u)
    (hd : ∀ i < k, DifferentiableAt ℝ (N i) u) (hn : ∀ i < k, ‖N i u‖ ≤ r) :
    DifferentiableAt ℝ (vector N Z k) u ∧ ‖vector N Z k u‖ ≤ r^k * ‖Z u‖ ∧
    r * ‖fderiv ℝ (vector N Z k) u‖ ≤ r^k * (r*‖fderiv ℝ Z u‖ +
      (∑ i ∈ Finset.range k, ‖fderiv ℝ (N i) u‖) * ‖Z u‖) := by
  induction k with
  | zero => simp [vector,hz]
  | succ k ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih (fun i hi => hd i (by omega)) (fun i hi => hn i (by omega))
    have hm := hn k (by omega)
    have hf := hd k (by omega)
    rw [vector,pow_succ,Finset.sum_range_succ]
    refine ⟨hf.clm_apply h₁,((N k u).le_of_opNorm_le hm _).trans ?_,?_⟩
    · rw [mul_comm (r^k),mul_assoc]
      exact mul_le_mul_of_nonneg_left h₂ hr.le
    refine (mul_le_mul_of_nonneg_left (derivative_step hf h₁) hr.le).trans ?_
    rw [mul_add,mul_left_comm r ‖N k u‖]
    refine (add_le_add (mul_le_mul hm h₃ (by positivity) hr.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
        (norm_nonneg (fderiv ℝ (N k) u))) hr.le)).trans ?_
    exact le_of_eq (by ring)

/-- Inverse sum. -/
theorem inverse_sum {ν : ℝ} {a : ℕ → ℝ} (hν : ν ∈ Ico (0:ℝ) 1) (hc : 0 ≤ C)
    (h : ∀ i < k, a i ≤ C * ν^(k-1-i)) :
    ∑ i ∈ Finset.range k, a i ≤ C * (1-ν)⁻¹ := by
  rw [← Finset.sum_range_reflect a k]
  have hg := hasSum_geometric_of_lt_one hν.1 hν.2
  rw [← hg.tsum_eq]
  refine (Finset.sum_le_sum (g := fun i => C*ν^i) ?_).trans ?_
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    convert h (k-1-i) (by omega) using 2
    congr 1
    omega
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (hg.summable.sum_le_tsum _ (fun _ _ => pow_nonneg hν.1 _)) hc
variable {f : ℕ → E2 → ℝ}

/-- Product of earlier cutoffs. -/
def pastCut (f : ℕ → E2 → ℝ) (k : ℕ) := ∏ i ∈ Finset.range k, f i

/-- Logarithm of the product density. -/
def logDensity (f : ℕ → E2 → ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, f i

/-- Cutoff product. -/
theorem cutoff_product (hf : ∀ i < k, DifferentiableAt ℝ (f i) u)
    (hb : ∀ i < k, ‖f i u‖ ≤ 1) :
    DifferentiableAt ℝ (pastCut f k) u ∧ ‖pastCut f k u‖ ≤ 1 ∧
    ‖fderiv ℝ (pastCut f k) u‖ ≤ ∑ i ∈ Finset.range k, ‖fderiv ℝ (f i) u‖ := by
  unfold pastCut
  induction k with
  | zero => simp [Pi.one_def]
  | succ k ih =>
    obtain ⟨ha,hb',hd⟩ := ih (fun i hi => hf i (by omega)) (fun i hi => hb i (by omega))
    rw [Finset.prod_range_succ,Finset.sum_range_succ]
    have hm := hf k (by omega)
    have hn := hb k (by omega)
    refine ⟨ha.mul hm,?_,?_⟩
    · rw [Pi.mul_apply,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb').trans hn
    rw [fderiv_mul ha hm,add_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hn).trans hd)
      (mul_le_of_le_one_left (norm_nonneg _) hb')

/-- Log gradient. -/
theorem log_gradient {ν : ℝ} (hν : ν ∈ Ico (0:ℝ) 1) (hc : 0 ≤ C)
    (hf : ∀ i < k, DifferentiableAt ℝ (f i) u)
    (hj : ∀ i < k, ‖fderiv ℝ (f i) u‖ ≤ C*ν^(k-1-i)) :
    ‖fderiv ℝ (logDensity f k) u‖ ≤ C*(1-ν)⁻¹ := by
  have h (i) (hi : i ∈ Finset.range k) := (hf i (Finset.mem_range.mp hi)).hasFDerivAt
  have he := (HasFDerivAt.sum h).fderiv
  unfold logDensity
  simp only [← Finset.sum_apply] at he
  rw [he,Finset.sum_apply]
  exact (norm_sum_le _ _).trans (inverse_sum hν hc hj)

/-- Uniform angular bounds in a final chart.
The geometric rate comes from contraction of the angular component
at each impact. Matrix derivatives are taken after inverse transport. -/
theorem angular_bounds {ν : ℝ} (hν : ν ∈ Ico (0:ℝ) 1) (hc : 0 ≤ C)
    (hz : DifferentiableAt ℝ Z u) (hd : ∀ i < k, DifferentiableAt ℝ (N i) u)
    (hn : ∀ i < k, ‖N i u‖ ≤ Angular.factor P)
    (hj : ∀ i < k, ‖fderiv ℝ (N i) u‖ ≤ C * ν^(k-1-i))
    (he : ‖Z u‖ ≤ C*e) (hi : ‖fderiv ℝ Z u‖ ≤ A*e) :
    let r := Angular.factor P
    DifferentiableAt ℝ (vector N Z k) u ∧ ‖vector N Z k u‖ ≤ C*(e*r^k) ∧
      ‖fderiv ℝ (vector N Z k) u‖ ≤ (A+C*(1-ν)⁻¹*C/r)*(e*r^k) := by
  intro r
  have hr : 0 < r := (Angular.factor_mem P).1
  obtain ⟨h₀,h₁,h₂⟩ := product hr hz hd hn
  have h3 := inverse_sum hν hc hj
  have h4 := sub_pos.mpr hν.2
  refine ⟨h₀,h₁.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans
    (le_of_eq (by ring))),?_⟩
  apply le_of_mul_le_mul_left _ hr
  refine h₂.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hi hr.le)
    (mul_le_mul h3 he (norm_nonneg _) (by positivity))) (by positivity)).trans ?_)
  exact le_of_eq (by field_simp)

end Flows.Billiards3D.Front.Rotation.Chart
