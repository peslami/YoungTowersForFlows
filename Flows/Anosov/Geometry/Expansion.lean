module

public import Flows.Anosov.Geometry.Annihilator
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Expansion factors of tangent lines -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology ContDiff RealInnerProductSpace
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Tangent length.
Use the given Riemannian metric in each fiber. -/
def len (x : M) (v : TangentSpace I₃ x) : ℝ :=
  let := A.metric
  ‖v‖

/-- Transport of tangent vectors.
Apply the differential of the fixed-time map. -/
def push (t : ℝ) (x : M) := mfderiv I₃ I₃ (A.act t) x

/-- Positive length.
A nonzero tangent vector has positive length. -/
theorem len_pos (x : M) {v : TangentSpace I₃ x} (hv : v ≠ 0) : 0 < A.len x v := by
  let := A.metric
  exact norm_pos_iff.mpr hv

/-- Scaling of length.
A scalar changes length by its absolute value. -/
theorem len_smul (x : M) (a : ℝ) (v : TangentSpace I₃ x) :
    A.len x (a • v) = |a| * A.len x v := by
  let := A.metric
  exact norm_smul a v

/-- Continuity of length.
Take the square root of the continuous inner product of a section with itself. -/
theorem len_continuous {N : Type} [TopologicalSpace N] {b : N → M}
    {v : ∀ x, TangentSpace I₃ (b x)} {p : N}
    (h : letI := A.smooth; ContinuousAt (fun x => (⟨b x,v x⟩ : TangentBundle I₃ M)) p) :
    ContinuousAt (fun x => A.len (b x) (v x)) p := by
  let := A.smooth
  let := A.metric
  obtain ⟨g,hg,hg'⟩ := A.regular.exists_contMDiff
  have : IsContinuousRiemannianBundle Space (fun x : M => TangentSpace I₃ x) :=
    ⟨g,hg.continuous,hg'⟩
  have hc := h.inner_bundle h
  simpa [len,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using hc.sqrt

/-- Composition of transports.
Differentiate the flow identity. -/
theorem push_comp (t s : ℝ) (x : M) (v : TangentSpace I₃ x) :
    A.push t (A.act s x) (A.push s x v) = A.push (t+s) x v := by
  have h := mfderiv_comp_apply x ((A.spatial t).mdifferentiable (by decide) (A.act s x))
    ((A.spatial s).mdifferentiable (by decide) x) v
  have he : A.act t ∘ A.act s = A.act (t+s) := funext (A.add t s)
  rw [he] at h
  exact h.symm

/-- Inverse transport.
Reverse the elapsed time to recover the initial vector. -/
theorem push_inverse (t : ℝ) (x : M) (v : TangentSpace I₃ x) :
    A.push (-t) (A.act t x) (A.push t x v) = v := by
  have he : A.act 0 = id := funext A.zero
  rw [A.push_comp,neg_add_cancel,push,he,mfderiv_id]
  rfl

/-- Preservation of nonzero vectors.
Apply the inverse transport to rule out a zero image. -/
theorem push_ne (t : ℝ) (x : M) {v : TangentSpace I₃ x} (hv : v ≠ 0) :
    A.push t x v ≠ 0 := fun h => hv ((A.push_inverse t x v).symm.trans
      ((congrArg (A.push (-t) (A.act t x)) h).trans (map_zero _)))

/-- Continuity after transport.
Compose a continuous tangent section with the tangent map at fixed time. -/
theorem len_push_continuous (t : ℝ) {v : ∀ x : M, TangentSpace I₃ x} {p : M}
    (h : letI := A.smooth; ContinuousAt (fun x => (⟨x,v x⟩ : TangentBundle I₃ M)) p) :
    ContinuousAt (fun x => A.len (A.act t x) (A.push t x (v x))) p := by
  let := A.smooth
  apply A.len_continuous
  have ht : ContinuousAt (tangentMap I₃ I₃ (A.act t)) (⟨p,v p⟩ : TangentBundle I₃ M) :=
    (A.spatial t p).continuousAt_tangentMap (by decide)
  exact ht.comp (f := fun x => (⟨x,v x⟩ : TangentBundle I₃ M)) h

/-- Length multiplier.
Require the same factor for every vector on the line. -/
def Multiplies (L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x))
    (t : ℝ) (x : M) (a : ℝ) : Prop :=
  ∀ v ∈ L x, A.len (A.act t x) (A.push t x v) = a * A.len x v

variable {L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}

/-- Ratio on a span.
The scalar multiplying a generator cancels in the ratio of lengths. -/
theorem ratio (t : ℝ) (x : M) (v : TangentSpace I₃ x) (hv : v ≠ 0)
    (hL : L x = Submodule.span ℝ {v}) :
    A.Multiplies L t x (A.len (A.act t x) (A.push t x v) / A.len x v) := by
  intro w hw
  rw [hL] at hw
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_smul,A.len_smul,A.len_smul,mul_left_comm,div_mul_cancel₀ _ (A.len_pos x hv).ne']

/-- Existence of the multiplier.
Use a local spanning section at the base point. -/
theorem exists_multiplier (hl : letI := A.smooth; LineField L) (t : ℝ) (x : M) :
    ∃ a : ℝ, 0 < a ∧ A.Multiplies L t x a := by
  obtain ⟨U,v,_,hx,_,h⟩ := hl x
  obtain ⟨hv,hL⟩ := h x hx
  exact ⟨_,div_pos (A.len_pos _ (A.push_ne _ x hv)) (A.len_pos _ hv),A.ratio _ _ _ hv hL⟩

/-- Uniqueness of the multiplier.
Test both factors on the same nonzero vector. -/
theorem multiplier_unique (hl : letI := A.smooth; LineField L) {a b t : ℝ} {x : M}
    (ha : A.Multiplies L t x a) (hb : A.Multiplies L t x b) : a = b := by
  obtain ⟨U,v,_,hx,_,h⟩ := hl x
  obtain ⟨hv,hL⟩ := h x hx
  have hv' : v x ∈ L x := by rw [hL]; exact Submodule.mem_span_singleton_self _
  exact mul_right_cancel₀ (A.len_pos x hv).ne' ((ha _ hv').symm.trans (hb _ hv'))

/-- Expansion factor.
Choose the positive multiplier for each point and fixed time. -/
def factor (L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x))
    (hl : letI := A.smooth; LineField L) (t : ℝ) (x : M) : ℝ :=
  (A.exists_multiplier hl t x).choose

/-- Positive expansion factor.
The chosen factor is positive in both time directions. -/
theorem factor_pos (hl : letI := A.smooth; LineField L) (t : ℝ) (x : M) :
    0 < A.factor L hl t x := (A.exists_multiplier hl t x).choose_spec.1

/-- Expansion identity.
The chosen multiplier applies to all vectors on the line. -/
theorem factor_spec (hl : letI := A.smooth; LineField L) (t : ℝ) (x : M) :
    A.Multiplies L t x (A.factor L hl t x) := (A.exists_multiplier hl t x).choose_spec.2

/-- Continuity of the expansion factor.
Compute the ratio in one local section with nonvanishing denominator. -/
theorem factor_continuous (hl : letI := A.smooth; LineField L) (t : ℝ) :
    Continuous (A.factor L hl t) := by
  let := A.smooth
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U,v,ho,hx,hc,h⟩ := hl x
  have hv := hc.continuousAt (ho.mem_nhds hx)
  apply ((A.len_push_continuous t hv).div (A.len_continuous hv)
    (A.len_pos x (h x hx).1).ne').congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with y hy
  exact A.multiplier_unique hl (A.factor_spec hl t y) (A.ratio t y (v y) (h y hy).1 (h y hy).2)

end Flows.Anosov.Flow
