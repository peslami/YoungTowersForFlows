module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Compact operators and invariant tensors -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric TensorProduct
open scoped ComplexConjugate InnerProductSpace TensorProduct
noncomputable section
namespace Flows.Framework.TimeMeans
open UniformSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "K" => Completion (E ⊗[ℂ] E)
local notation "J₀" => E ≃ₗᵢ⋆[ℂ] E

/-- Operator of a finite tensor.
The second factor is conjugated before taking the inner product. -/
def finiteOp (J : J₀) : E ⊗[ℂ] E →ₗ[ℂ] (E →L[ℂ] E) :=
  TensorProduct.lift {
    toFun := fun x => (rankOne ℂ x).toLinearMap.comp J.toLinearEquiv.toLinearMap
    map_add' := by intro x y; ext; simp
    map_smul' := by intro c x; ext; simp }

/-- Matrix coefficients on elementary tensors. -/
theorem matrix (J : J₀) (p : E ⊗[ℂ] E) (x y : E) :
    ⟪x,finiteOp J p (J y)⟫_ℂ = ⟪x ⊗ₜ[ℂ] y,p⟫_ℂ := by
  induction p using TensorProduct.inductionOn with
  | add p q hp hq => simp only [map_add,add_apply,inner_add_right,hp,hq]
  | tmul a b =>
    change ⟪x,rankOne ℂ a (J b) (J y)⟫_ℂ = _
    rw [rankOne_apply,inner_smul_right,inner_tmul,mul_comm]
    congr 1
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

/-- Operator norm controlled by the tensor norm. -/
theorem op_bound (J : J₀) (p : E ⊗[ℂ] E) : ‖finiteOp J p‖ ≤ ‖p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  obtain ⟨y,rfl⟩ := J.surjective v
  let z := finiteOp J p (J y)
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  have hb := norm_inner_le_norm (𝕜 := ℂ) (x := z ⊗ₜ[ℂ] y) (y := p)
  rw [← matrix J,norm_tmul] at hb
  change ‖⟪z,z⟫_ℂ‖ ≤ _ at hb
  rw [inner_self_eq_norm_sq_to_K] at hb
  simpa [z,sq,mul_assoc,mul_comm,mul_left_comm] using hb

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

/-- Operator of a square-integrable kernel. -/
def operator (J : J₀) : K →L[ℂ] (E →L[ℂ] E) :=
  ((finiteOp J).mkContinuous 1 (by simpa using op_bound J)).extend Completion.toComplL

/-- Extension on finite tensors. -/
theorem operator_coe (J : J₀) (p : E ⊗[ℂ] E) : operator J p = finiteOp J p :=
  ContinuousLinearMap.extend_eq _ (e := Completion.toComplL)
    Completion.denseRange_coe (Completion.isUniformInducing_coe _) p

/-- Compactness by finite tensor approximation. -/
theorem compact (J : J₀) (p : K) : IsCompactOperator (operator J p) := by
  induction p using Completion.induction_on with
  | hp => exact isClosed_setOfPred_isCompactOperator.preimage (operator J).continuous
  | ih p =>
    rw [operator_coe]
    induction p using TensorProduct.inductionOn with
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | tmul a b =>
      have hi : IsCompactOperator (id : ℂ → ℂ) :=
        (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
      exact (hi.comp_clm (innerSL ℂ (J b))).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ a)

/-- Matrix coefficients on the completion. -/
theorem coefficient (J : J₀) (p : K) (x y : E) :
    ⟪x,operator J p (J y)⟫_ℂ = ⟪((x ⊗ₜ[ℂ] y : E ⊗[ℂ] E) : K),p⟫_ℂ := by
  induction p using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih p => rw [operator_coe,Completion.inner_coe,matrix]

/-- Testing on products detects every kernel. -/
theorem faithful (J : J₀) {p : K} (hp : operator J p = 0) : p = 0 := by
  have he (q : K) : ⟪q,p⟫_ℂ = 0 := by
    induction q using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_const
    | ih q =>
      induction q using TensorProduct.inductionOn with
      | add a b ha hb => rw [Completion.coe_add,inner_add_left,ha,hb,add_zero]
      | tmul x y => rw [← coefficient J,hp]; simp
  exact inner_self_eq_zero.mp (he p)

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

open Module Module.End

/-- A common eigenvector for all elapsed times. -/
theorem simultaneous (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (hn : finrank ℂ V ≤ n)
    (F : ℝ → V →ₗ[ℂ] V) (hc : ∀ t s x, F t (F s x) = F s (F t x)) :
    ∃ x : V, x ≠ 0 ∧ ∀ t, ∃ c : ℂ, F t x = c • x := by
  induction n generalizing V with
  | zero => exact False.elim ((not_lt_of_ge hn) (finrank_pos))
  | succ n ih =>
    by_cases h : ∀ t, ∃ c : ℂ, ∀ x, F t x = c • x
    · obtain ⟨x,hx⟩ := exists_ne (0 : V)
      exact ⟨x,hx,fun t => ⟨_,(h t).choose_spec x⟩⟩
    push Not at h
    obtain ⟨t,ht⟩ := h
    obtain ⟨c,hc'⟩ := exists_eigenvalue (F t)
    let W := eigenspace (F t) c
    have hw : W < ⊤ := by
      obtain ⟨y,hy⟩ := ht c
      exact lt_top_iff_ne_top.mpr fun he => hy (mem_eigenspace_iff.mp
        (show y ∈ W from he.symm ▸ Submodule.mem_top))
    have hn' := Submodule.finrank_lt_finrank_of_lt hw
    rw [finrank_top] at hn'
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hc'
    have inv (s) : ∀ x ∈ W, F s x ∈ W := by
      intro x hx
      rw [mem_eigenspace_iff] at hx ⊢
      rw [hc, hx,map_smul]
    let G := fun s => (F s).restrict (inv s)
    obtain ⟨x,hx,hg⟩ := ih W (Nat.le_of_lt_succ (hn'.trans_le hn)) G
      (fun t s x => Subtype.ext (hc t s x))
    exact ⟨x,fun h => hx (Subtype.ext h),fun s =>
      ⟨_,congrArg Subtype.val (hg s).choose_spec⟩⟩

/-- Unitary action on the centered complex space. -/
structure Action (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  U : ℝ → E ≃ₗᵢ[ℂ] E
  add : ∀ s t x, U (s+t) x = U s (U t x)
  cont : ∀ x, Continuous fun t => U t x
  J : E ≃ₗᵢ⋆[ℂ] E
  real : ∀ t x, J (U t x) = U t (J x)

/-- Absence of invariant lines. -/
def NoLine (a : Action E) := ∀ x, (∀ t, ∃ c : ℂ, a.U t x = c • x) → x = 0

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

open Module Module.End ContinuousLinearMap
variable {a : Action E}

omit [CompleteSpace E] in
/-- Identity at zero. -/
theorem Action.zero (a : Action E) (x : E) : a.U 0 x = x := by
  apply (a.U 0).injective
  rw [← a.add,zero_add]

omit [CompleteSpace E] in
/-- Moving time to the other argument. -/
theorem Action.flip (a : Action E) (s : ℝ) (x y : E) :
    ⟪x,a.U s y⟫_ℂ = ⟪a.U (-s) x,y⟫_ℂ := by
  rw [← (a.U s).inner_map_map (a.U (-s) x) y,← a.add,add_neg_cancel,a.zero]

/-- Vanishing of a compact intertwining operator. -/
theorem vanish (h : NoLine a) {A : E →L[ℂ] E} (hp : IsCompactOperator A)
    (hc : ∀ t x, A (a.U t x) = a.U t (A x)) : A = 0 := by
  let S := (adjoint A).comp A
  have hs : IsCompactOperator S := hp.clm_comp (adjoint A)
  have hS : S.toLinearMap.IsSymmetric := by
    intro x y
    exact (adjoint_inner_left A y (A x)).trans (adjoint_inner_right A x (A y)).symm
  have he (t x) : S (a.U t x) = a.U t (S x) := by
    apply ext_inner_left ℂ
    intro y
    simp only [S,comp_apply,adjoint_inner_right,a.flip,hc]
  apply adjoint_comp_self_eq_zero_iff.mp
  apply (eq_zero_of_forall_hasEigenvalue_eq_zero hs hS).mp
  intro c hc'
  by_contra hn
  let W := eigenspace S.toLinearMap c
  have : FiniteDimensional ℂ W := finite_dimensional_eigenspace hs c hn
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hc'
  have inv (t) : ∀ x ∈ W, a.U t x ∈ W := by
    intro x hx
    rw [mem_eigenspace_iff] at hx ⊢
    change S x = _ at hx
    change S _ = _
    rw [he,hx,map_smul]
  let F := fun t => (a.U t).toLinearEquiv.toLinearMap.restrict (inv t)
  obtain ⟨x,hx,hc⟩ := simultaneous _ W le_rfl F (fun s t v => Subtype.ext
    (show a.U s (a.U t v) = a.U t (a.U s v) by rw [← a.add,← a.add,add_comm]))
  exact hx (Subtype.ext (h x (fun t => ⟨_,congrArg Subtype.val (hc t).choose_spec⟩)))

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

/-- Elementary kernel and simultaneous action. -/
def pair (x y : E) : K := ↑(x ⊗ₜ[ℂ] y)

/-- Simultaneous action. -/
def diagonal (a : Action E) (t : ℝ) : K →ₗᵢ[ℂ] K :=
  (TensorProduct.mapIsometry (a.U t).toLinearIsometry (a.U t).toLinearIsometry).completion

variable {a : Action E}
omit [CompleteSpace E] in
/-- Action on elementary tensors. -/
theorem diagonal_pair (a : Action E) (t : ℝ) (x y : E) :
    diagonal a t (pair x y) = pair (a.U t x) (a.U t y) := by
  rw [diagonal,pair,LinearIsometry.completion_apply_coe,mapIsometry_apply,map_tmul]
  rfl

/-- Invariant kernels on the centered product. -/
theorem invariant_kernel (h : NoLine a) {p : K}
    (hp : ∀ t x y, ⟪pair (a.U t x) (a.U t y),p⟫_ℂ = ⟪pair x y,p⟫_ℂ) : p = 0 := by
  apply faithful a.J
  apply vanish h (compact _ _)
  intro t z
  obtain ⟨y,rfl⟩ := a.J.surjective z
  apply ext_inner_left ℂ
  intro x
  obtain ⟨v,rfl⟩ := (a.U t).surjective x
  rw [← a.real,coefficient,(a.U t).inner_map_map,coefficient]
  exact hp t v y

/-- Density of differences of elementary kernels. -/
theorem dense (h : NoLine a) {S : Submodule ℂ K} (hs : IsClosed (S : Set K))
    (hd : ∀ t x y, pair (a.U t x) (a.U t y) - pair x y ∈ S) : S = ⊤ := by
  have : CompleteSpace S := hs.completeSpace_coe
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun p hp => show p = 0 from invariant_kernel h ?_
  intro t x y
  have hh := (S.mem_orthogonal p).mp hp _ (hd t x y)
  rwa [inner_sub_left,sub_eq_zero] at hh

end Flows.Framework.TimeMeans
end
