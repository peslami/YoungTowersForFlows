module

public import ErgodicTheory.Spectral.TimeTensor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Uniform time averages on a complex Hilbert space -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric TensorProduct
open scoped ComplexConjugate InnerProductSpace TensorProduct
noncomputable section
namespace Flows.Framework.TimeMeans
open UniformSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "K" => Completion (E ⊗[ℂ] E)
local notation "J₀" => E ≃ₗᵢ⋆[ℂ] E

variable (a : Action E)
/-- Strong continuity of the diagonal action. -/
theorem continuous_diagonal (p : K) : Continuous fun t => diagonal a t p := by
  have h (q : E ⊗[ℂ] E) : Continuous fun t => diagonal a t (q : K) := by
    induction q using TensorProduct.inductionOn with
    | tmul x y =>
      change Continuous fun t => diagonal a t (pair x y)
      simp_rw [diagonal_pair]
      exact (Completion.continuous_coe _).comp
        ((TensorProduct.continuous_tmul (𝕜 := ℂ)).comp ((a.cont x).prodMk (a.cont y)))
    | add u v hu hv =>
      simp_rw [Completion.coe_add,map_add]
      exact hu.add hv
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨q,hq⟩ := Completion.denseRange_coe.exists_dist_lt p (by positivity : 0 < ε/3)
  obtain ⟨δ,hδ,hc⟩ := Metric.continuous_iff.mp (h q) t (ε/3) (by positivity)
  refine ⟨δ,hδ,fun s hs => ?_⟩
  have hu := dist_triangle (diagonal a s p) (diagonal a s q) (diagonal a t p)
  have hv := dist_triangle_right (diagonal a s q) (diagonal a t p) (diagonal a t q)
  rw [(diagonal a s).isometry.dist_eq] at hu
  rw [(diagonal a t).isometry.dist_eq] at hv
  linarith [hc s hs]

/-- Average at late elapsed times. -/
def avg (T : ℝ) (p : K) := (↑(T⁻¹) : ℂ) • ∫ t in T..2*T, diagonal a t p

/-- Subtraction under the average. -/
theorem avg_sub (T : ℝ) (p q : K) : avg a T (p-q) = avg a T p - avg a T q := by
  simp only [avg,map_sub,intervalIntegral.integral_sub
    ((continuous_diagonal a p).intervalIntegrable _ _) ((continuous_diagonal a q).intervalIntegrable _ _),
    smul_sub]

/-- Contraction for positive times. -/
theorem avg_bound {T : ℝ} (hT : 0 < T) (p : K) : ‖avg a T p‖ ≤ ‖p‖ := by
  rw [avg,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hT),inv_mul_le_iff₀ hT]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t _ => (diagonal a t).norm_map p |>.le)).trans_eq ?_
  rw [show 2*T-T = T by ring,abs_of_pos hT,mul_comm]

end Flows.Framework.TimeMeans
end

open MeasureTheory Set Filter Topology Metric TensorProduct
open scoped ComplexConjugate InnerProductSpace TensorProduct
noncomputable section
namespace Flows.Framework.TimeMeans
open UniformSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "K" => Completion (E ⊗[ℂ] E)
local notation "J₀" => E ≃ₗᵢ⋆[ℂ] E

variable (a : Action E)

/-- Time translation leaves two end intervals. -/
theorem shift_bound {T : ℝ} (hT : 0 < T) (s : ℝ) (x y : E) :
    ‖avg a T (pair (a.U s x) (a.U s y) - pair x y)‖ ≤
      T⁻¹ * (2*‖pair x y‖*|s|) := by
  let f := fun t => diagonal a t (pair x y)
  have hf : Continuous f := continuous_diagonal _ _
  have he (t) : diagonal a t (pair (a.U s x) (a.U s y)) = f (t+s) := by
    simp only [f,diagonal_pair,a.add]
  have hb (t : ℝ) : ‖∫ u in t+s..t, f u‖ ≤ ‖pair x y‖ * |s| := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u _ => ((diagonal a u).norm_map (pair x y)).le)).trans_eq ?_
    rw [show t-(t+s) = -s by ring,abs_neg]
  rw [avg_sub,avg,avg,← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hT)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_right,intervalIntegral.integral_interval_sub_interval_comm
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  refine (norm_sub_le _ _).trans ?_
  linarith only [hb T,hb (2*T)]

/-- Scalar multiplication under the average. -/
theorem avg_smul (T : ℝ) (p : K) (c : ℂ) : avg a T (c • p) = c • avg a T p := by
  simp only [avg,map_smul,intervalIntegral.integral_smul]
  rw [smul_comm]

end Flows.Framework.TimeMeans
end

open MeasureTheory Set Filter Topology Metric TensorProduct
open scoped ComplexConjugate InnerProductSpace TensorProduct
noncomputable section
namespace Flows.Framework.TimeMeans
open UniformSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "K" => Completion (E ⊗[ℂ] E)
local notation "J₀" => E ≃ₗᵢ⋆[ℂ] E

variable {a : Action E}

/-- Kernels with vanishing averages. -/
def nullSpace (a : Action E) : Submodule ℂ K where
  carrier := {p | Tendsto (fun T => avg a T p) atTop (𝓝 0)}
  zero_mem' := by simp [avg]
  add_mem' := by
    intro p q hp hq
    have he (T) : avg a T (p+q) = avg a T p + avg a T q :=
      sub_eq_iff_eq_add.mp (by rw [← avg_sub,add_sub_cancel_right])
    simp_rw [mem_ofPred,he]
    change Tendsto (fun T => avg a T p) atTop (𝓝 0) at hp
    change Tendsto (fun T => avg a T q) atTop (𝓝 0) at hq
    simpa using hp.add hq
  smul_mem' := by
    intro c p hp
    simp_rw [mem_ofPred,avg_smul]
    simpa using (show Tendsto (fun T => avg a T p) atTop (𝓝 0) from hp).const_smul c

omit [CompleteSpace E] in
/-- Closedness of the convergence space. -/
theorem null_closed (a : Action E) : IsClosed (nullSpace a : Set K) := by
  apply isClosed_of_closure_subset
  intro p hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q,hq,hδ⟩ := Metric.mem_closure_iff.mp hp (ε/2) (by positivity)
  change Tendsto (fun T => avg a T q) atTop (𝓝 0) at hq
  filter_upwards [Metric.tendsto_nhds.mp hq (ε/2) (by positivity),eventually_gt_atTop 0]
    with T hT hpos
  have hi := avg_bound a hpos (p-q)
  rw [avg_sub,← dist_eq_norm,← dist_eq_norm] at hi
  exact (dist_triangle _ (avg a T q) _).trans_lt (by linarith)

/-- Mean convergence for the simultaneous action. -/
theorem mean (h : NoLine a) (p : K) : Tendsto (fun T => avg a T p) atTop (𝓝 0) := by
  change p ∈ nullSpace a
  suffices he : nullSpace a = ⊤ from he.symm ▸ Submodule.mem_top
  apply dense h (null_closed a)
  intro s x y
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop (0:ℝ)).mono fun T hT => shift_bound a hT s x y) ?_
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (2*‖pair x y‖*|s|)

end Flows.Framework.TimeMeans
end

open MeasureTheory Set Filter Topology Metric TensorProduct
open scoped ComplexConjugate InnerProductSpace TensorProduct
noncomputable section
namespace Flows.Framework.TimeMeans
open UniformSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "K" => Completion (E ⊗[ℂ] E)
local notation "J₀" => E ≃ₗᵢ⋆[ℂ] E

variable {a : Action E}

omit [CompleteSpace E] in
/-- Conjugation of the inner product. -/
theorem anti_inner (J : J₀) (b y : E) : ⟪J b,J y⟫_ℂ = ⟪y,b⟫_ℂ := by
  have hr (v w : E) : (⟪J v,J w⟫_ℂ).re = (⟪v,w⟫_ℂ).re := by
    change RCLike.re ⟪J v,J w⟫_ℂ = RCLike.re ⟪v,w⟫_ℂ
    rw [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,← map_add,← map_sub]
    simp only [J.norm_map]
  have hi := hr b (Complex.I • y)
  rw [map_smulₛₗ] at hi
  simp [inner_smul_right] at hi
  rw [← inner_conj_symm y b]
  exact Complex.ext (hr b y) hi

omit [CompleteSpace E] in
/-- Squared correlation as a matrix coefficient. -/
theorem square (a : Action E) (f g : E) (t : ℝ) :
    ⟪pair f (a.J f),diagonal a t (pair g (a.J g))⟫_ℂ =
      (↑(‖⟪f,a.U t g⟫_ℂ‖^2) : ℂ) := by
  rw [diagonal_pair,← a.real,pair,pair,Completion.inner_coe,inner_tmul,anti_inner,
    ← inner_conj_symm (a.U t g) f,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- Quadratic average over the late interval. -/
def quadratic (a : Action E) (T : ℝ) (f g : E) : ℝ :=
  T⁻¹ * ∫ t in T..2*T, ‖⟪f,a.U t g⟫_ℂ‖^2

omit [CompleteSpace E] in
/-- Tensor expression for the average. -/
theorem quadratic_eq (a : Action E) (T : ℝ) (f g : E) :
    (quadratic a T f g : ℂ) = ⟪pair f (a.J f),avg a T (pair g (a.J g))⟫_ℂ := by
  rw [quadratic,Complex.ofReal_mul,← intervalIntegral.integral_ofReal,avg,inner_smul_right]
  congr 1
  exact (intervalIntegral.integral_congr (fun t _ => (square a f g t).symm)).trans
    ((innerSL ℂ (pair f (a.J f))).intervalIntegral_comp_comm
      ((continuous_diagonal a (pair g (a.J g))).intervalIntegrable _ _))

/-- Uniformity over the entire initial ball. -/
theorem uniform (h : NoLine a) (g : E) (M : ℝ) :
    ∀ ε > (0:ℝ), ∀ᶠ T in atTop, ∀ f : E, ‖f‖ ≤ M → |quadratic a T f g| < ε := by
  intro ε hε
  have hl := ((mean h (pair g (a.J g))).norm.const_mul (M^2))
  rw [norm_zero,mul_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with T hT
  intro f hf
  rw [← Real.norm_eq_abs,← Complex.norm_real,quadratic_eq]
  refine (norm_inner_le_norm _ _).trans_lt (lt_of_le_of_lt ?_ hT)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [pair,Completion.norm_coe,norm_tmul,a.J.norm_map,sq]
  exact mul_self_le_mul_self (norm_nonneg _) hf

end Flows.Framework.TimeMeans
end

open MeasureTheory Set Filter Topology Metric TensorProduct
open scoped ComplexConjugate InnerProductSpace TensorProduct
noncomputable section
namespace Flows.Framework.TimeMeans
open UniformSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "K" => Completion (E ⊗[ℂ] E)
local notation "J₀" => E ≃ₗᵢ⋆[ℂ] E

/-- Frequency of a continuous unitary character.
Integrate over a short interval with nonzero integral and differentiate
its translates. This avoids a choice of argument. -/
theorem frequency {χ : ℝ → ℂ} (hc : Continuous χ) (hz : χ 0 = 1)
    (hm : ∀ s t, χ (s+t) = χ s * χ t) (hu : ∀ s, ‖χ s‖ = 1) :
    ∃ b : ℝ, ∀ t : ℝ, χ t = Complex.exp (↑t * (↑b * Complex.I)) := by
  let F (t : ℝ) := ∫ s in (0:ℝ)..t, χ s
  have hd (t) : HasDerivAt F (χ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  obtain ⟨c,hc'⟩ : ∃ c, F c ≠ 0 := by
    by_contra! he
    have h := (hd 0).deriv
    rw [show F = fun _ => 0 from funext he,deriv_const,hz] at h
    exact zero_ne_one h
  let z := (χ c - 1) / F c
  have eq : χ = fun t => (F (c+t) - F t) / F c := by
    ext1 t
    rw [eq_div_iff hc']
    unfold F
    rw [intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),← intervalIntegral.integral_const_mul]
    simpa only [hm,mul_comm,zero_add] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := c) χ t)
  have hd' (t) : HasDerivAt χ (χ t*z) t := by
    have h := (((hd (c+t)).comp_const_add c t).sub (hd t)).div_const (F c)
    rw [hm] at h
    rw [show χ t*z = (χ c * χ t - χ t) / F c by unfold z; ring]
    exact h.congr_of_eventuallyEq (Eventually.of_forall (congrFun eq))
  let g := fun t : ℝ => χ t * Complex.exp (-(↑t * z))
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have ht : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    convert (hd' t).mul ((ht.mul_const z).neg.cexp) using 1
    ring
  have he (t : ℝ) : χ t = Complex.exp (↑t*z) := by
    have e := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt)
      (fun x => (hg x).deriv) t 0
    simpa [g,hz,Complex.exp_neg,← div_eq_mul_inv,div_eq_one_iff_eq
      (Complex.exp_ne_zero _)] using e
  have hr := hu 1
  rw [he,Complex.ofReal_one,one_mul,Complex.norm_exp,Real.exp_eq_one_iff] at hr
  refine ⟨z.im,fun t => ?_⟩
  rw [he,show (z.im : ℂ)*Complex.I = z by apply Complex.ext <;> simp [hr]]

end Flows.Framework.TimeMeans
end

open MeasureTheory Set Filter Topology Metric TensorProduct
open scoped ComplexConjugate InnerProductSpace TensorProduct
noncomputable section
namespace Flows.Framework.TimeMeans
open UniformSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "K" => Completion (E ⊗[ℂ] E)
local notation "J₀" => E ≃ₗᵢ⋆[ℂ] E

/-- Rotation on a line. -/
def phase (b t : ℝ) := Complex.exp (↑t * (↑b * Complex.I))
/-- Rotation of a vector. -/
def Rotates (a : Action E) (b : ℝ) (x : E) := ∀ t, a.U t x = phase b t • x

/-- Unit modulus. -/
theorem phase_unit (b t : ℝ) : ‖phase b t‖ = 1 := by simp [phase,Complex.norm_exp]

/-- Addition of phases. -/
theorem phase_add (b s t : ℝ) : phase b (s+t) = phase b s * phase b t := by
  rw [phase,phase,phase,Complex.ofReal_add,add_mul,Complex.exp_add]

/-- An invariant line gives a rotation. -/
theorem line {a : Action E} {x : E} (hx : x ≠ 0)
    (he : ∀ t, ∃ c : ℂ, a.U t x = c • x) : ∃ b, Rotates a b x := by
  choose χ hχ using he
  have hn (s) : ‖χ s‖ = 1 := by
    have h := (a.U s).norm_map x
    rw [hχ,norm_smul] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (h.trans (one_mul _).symm)
  have hm (s t) : χ (s+t) = χ s * χ t := by
    apply smul_left_injective ℂ hx
    dsimp only
    rw [← hχ,a.add,hχ t,map_smul,hχ,mul_comm,mul_smul]
  have hz : χ 0 = 1 := by
    apply smul_left_injective ℂ hx
    dsimp only
    rw [← hχ,a.zero,one_smul]
  have hc : Continuous χ := by
    have eq : χ = fun t => ⟪x,a.U t x⟫_ℂ / ⟪x,x⟫_ℂ := by
      ext1 t
      rw [hχ,inner_smul_right,mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hx)]
    rw [eq]
    exact (continuous_const.inner (a.cont x)).div_const _
  obtain ⟨b,hb⟩ := frequency hc hz hm hn
  exact ⟨b,fun t => by rw [hχ,hb]; rfl⟩

end Flows.Framework.TimeMeans
end
