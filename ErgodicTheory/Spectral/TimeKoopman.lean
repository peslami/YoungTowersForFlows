module

public import ErgodicTheory.Spectral.TimeDiagonal
public import ErgodicTheory.Spectral.EigenErgodic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Translation on the centered subspace

The flow acts by composition on complex observables. Orthogonal
projection will allow an arbitrary initial observable in the
time average of squared correlations. -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate InnerProductSpace ENNReal
noncomputable section
namespace Flows.Framework.TimeMeans
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
local notation "H" => Lp ℂ 2 μ

variable {ψ : BorelFlow X} (hp : ∀ t, MeasurePreserving (ψ.act t) μ μ)

/-- Composition with a time map. -/
def pull (t : ℝ) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (ψ.act t) (hp t)

/-- For Lemma 7.3. Strong continuity on complex observables. -/
def ContinuousAction := ∀ x : H, Continuous fun t => pull hp t x

/-- Composition on representatives. -/
theorem pull_eq (t : ℝ) (x : H) : ⇑(pull hp t x) =ᵐ[μ] ⇑x ∘ ψ.act t :=
  Lp.coeFn_compMeasurePreserving x (hp t)

/-- Identity at time zero. -/
theorem pull_zero (x : H) : pull hp 0 x = x := by
  apply Lp.ext
  filter_upwards [pull_eq hp 0 x] with y hy
  simpa only [Function.comp_apply,ψ.zero] using hy

/-- Addition of elapsed times.
Composition reverses the order of the two maps. The times commute. -/
theorem pull_add (s t : ℝ) (x : H) : pull hp (s+t) x = pull hp s (pull hp t x) := by
  apply Lp.ext
  filter_upwards [pull_eq hp (s+t) x,pull_eq hp s (pull hp t x),
    (hp s).quasiMeasurePreserving.ae (pull_eq hp t x)] with y h₀ h₁ h₂
  simp only [Function.comp_apply] at *
  rw [h₀,h₁,h₂,add_comm s t,ψ.add]

variable [IsFiniteMeasure μ]

/-- Closed subspace of observables with zero integral. -/
def centered (μ : Measure X) [IsFiniteMeasure μ] :=
  (innerSL ℂ (Lp.const 2 μ (1:ℂ))).ker

/-- Completeness of the centered subspace. -/
instance : CompleteSpace (centered μ) :=
  (innerSL ℂ (Lp.const 2 μ (1:ℂ))).isClosed_ker.completeSpace_coe

/-- Integral characterization. -/
theorem center_iff (x : H) : x ∈ centered μ ↔ (∫ y, x y ∂μ) = 0 := by
  change ⟪Lp.const 2 μ (1:ℂ),x⟫_ℂ = 0 ↔ _
  rw [L2.inner_def]
  have he : (fun y => ⟪Lp.const 2 μ (1:ℂ) y,x y⟫_ℂ) =ᵐ[μ] ⇑x := by
    filter_upwards [Lp.coeFn_const 2 μ (1:ℂ)] with y hy
    rw [hy]
    simp
  rw [integral_congr_ae he]

/-- Invariance of constants. -/
theorem pull_const (t : ℝ) : pull hp t (Lp.const 2 μ (1:ℂ)) = Lp.const 2 μ (1:ℂ) := by
  apply Lp.ext
  filter_upwards [pull_eq hp t (Lp.const 2 μ (1:ℂ)),Lp.coeFn_const 2 μ (1:ℂ),
    (hp t).quasiMeasurePreserving.ae (Lp.coeFn_const 2 μ (1:ℂ))] with y hy h h'
  exact hy.trans (h'.trans h.symm)

/-- Invariance of the centered subspace. -/
theorem pull_center (t : ℝ) (x : H) (hx : x ∈ centered μ) : pull hp t x ∈ centered μ := by
  change ⟪Lp.const 2 μ (1:ℂ),pull hp t x⟫_ℂ = 0
  rw [← pull_const hp t,(pull hp t).inner_map_map]
  exact hx

/-- Centering under conjugation. -/
theorem conj_center (x : H) (hx : x ∈ centered μ) : star x ∈ centered μ := by
  rw [center_iff] at *
  rw [integral_congr_ae (Lp.coeFn_star x)]
  change (∫ y, conj (x y) ∂μ) = 0
  rw [integral_conj,hx,map_zero]

omit [IsFiniteMeasure μ] in
/-- Conjugation of sums. -/
theorem star_add_lp (u v : H) : star (u+v) = star u + star v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (u+v),Lp.coeFn_add u v,Lp.coeFn_add (star u) (star v),
    Lp.coeFn_star u,Lp.coeFn_star v] with z h₀ h₁ h₂ h₃ h₄
  simp only [h₀,h₁,h₂,h₃,h₄,Pi.star_apply,Pi.add_apply,star_add]

omit [IsFiniteMeasure μ] in
/-- Conjugation of scalar multiples. -/
theorem star_scale_lp (c : ℂ) (u : H) : star (c • u) = conj c • star u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (c • u),Lp.coeFn_smul c u,
    Lp.coeFn_smul (conj c) (star u),Lp.coeFn_star u] with z h₀ h₁ h₂ h₃
  simp only [h₀,h₁,h₂,h₃,Pi.star_apply,Pi.smul_apply,star_smul]
  rfl

omit [IsFiniteMeasure μ] in
/-- Norm under conjugation. -/
theorem norm_star_lp (u : H) : ‖star u‖ = ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_norm_ae (f := ⇑(star u)) (g := ⇑u)
    (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_]
  filter_upwards [Lp.coeFn_star u] with z hz
  rw [hz,Pi.star_apply,norm_star]

/-- Conjugation on the centered subspace. -/
def conjugate (μ : Measure X) [IsFiniteMeasure μ] : centered μ ≃ₗᵢ⋆[ℂ] centered μ where
  toFun x := ⟨star x.val,conj_center _ x.property⟩
  invFun x := ⟨star x.val,conj_center _ x.property⟩
  left_inv x := Subtype.ext (star_star x.val)
  right_inv x := Subtype.ext (star_star x.val)
  map_add' x y := Subtype.ext (star_add_lp x.val y.val)
  map_smul' c x := Subtype.ext (star_scale_lp c x.val)
  norm_map' x := norm_star_lp x.val

/-- Invertible translations of centered observables. -/
def shift (t : ℝ) : centered μ ≃ₗᵢ[ℂ] centered μ where
  toFun x := ⟨pull hp t x.val,pull_center hp t _ x.property⟩
  invFun x := ⟨pull hp (-t) x.val,pull_center hp (-t) _ x.property⟩
  left_inv x := Subtype.ext (show pull hp (-t) (pull hp t x.val) = x.val by
    rw [← pull_add,neg_add_cancel,pull_zero])
  right_inv x := Subtype.ext (show pull hp t (pull hp (-t) x.val) = x.val by
    rw [← pull_add,add_neg_cancel,pull_zero])
  map_add' x y := Subtype.ext (map_add (pull hp t) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (pull hp t) c x.val)
  norm_map' x := (pull hp t).norm_map x.val

omit [IsFiniteMeasure μ] in
/-- Conjugation commutes with translation. -/
theorem pull_star (t : ℝ) (x : H) : star (pull hp t x) = pull hp t (star x) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (pull hp t x),pull_eq hp t x,pull_eq hp t (star x),
    (hp t).quasiMeasurePreserving.ae (Lp.coeFn_star x)] with y hy h₁ h₂ h₃
  simp only [Function.comp_apply,Pi.star_apply] at *
  rw [hy,h₁,h₂,h₃]

/-- Continuous action on the centered subspace. -/
def action (hc : ContinuousAction hp) : Action (centered μ) where
  U := shift hp
  add s t x := Subtype.ext (pull_add hp s t x.val)
  cont x := (hc x.val).subtype_mk _
  J := conjugate μ
  real t x := Subtype.ext (pull_star hp t x.val)

/-- Average of squared complex correlations. -/
def squared (ψ : BorelFlow X) (T : ℝ) (f g : H) :=
  T⁻¹ * ∫ t in T..2*T, ‖∫ x, conj (f x) * g (ψ.act t x) ∂μ‖ ^ 2

omit [IsFiniteMeasure μ] in
/-- Correlation as an inner product. -/
theorem inner_flow (t : ℝ) (f g : H) :
    ⟪f,pull hp t g⟫_ℂ = ∫ x, conj (f x) * g (ψ.act t x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pull_eq hp t g] with x hx
  rw [hx,RCLike.inner_apply,mul_comm]
  rfl

/-- Uniform estimate for complex observables.
Only the final observable must have integral zero. Projecting the initial
observable onto the centered subspace preserves the correlation
and does not increase its norm. -/
theorem late (hc : ContinuousAction hp) (h : NoLine (action hp hc))
    (g : H) (hg : (∫ x, g x ∂μ) = 0) (M : ℝ) :
    ∀ ε > (0:ℝ), ∀ᶠ T in atTop, ∀ f : H, ‖f‖ ≤ M → |squared ψ T f g| < ε := by
  let g₀ : centered μ := ⟨g,(center_iff g).mpr hg⟩
  intro ε hε
  filter_upwards [uniform h g₀ M ε hε] with T hT
  intro f hf
  let p := (centered μ).orthogonalProjectionOnto f
  have heq : squared ψ T f g = quadratic (action hp hc) T p g₀ := by
    unfold squared quadratic
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [p]
    rw [← inner_flow hp,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    rfl
  rw [heq]
  exact hT p (((centered μ).norm_projection_orthogonal_le f).trans hf)

end Flows.Framework.TimeMeans
end
