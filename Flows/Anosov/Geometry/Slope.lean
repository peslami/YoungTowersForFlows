module

public import Flows.Anosov.Geometry.Backward

/-! # Slope coordinates modulo the generator -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter Real
open scoped Topology
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
  {p : M} {u w v : TangentSpace I₃ p} {a b r : ℝ}

/-- Invariant axes.
Use one unit vector on each strong line, with the unstable vector first. -/
def Axes (A : Flow M) (p : M) (u w : TangentSpace I₃ p) : Prop :=
  u ∈ A.unstable p ∧ A.len p u = 1 ∧ w ∈ A.stable p ∧ A.len p w = 1

/-- Quotient slope.
Represent a line modulo the generator using either ordering of the axes. -/
def Slope (A : Flow M) (p : M) (u w : TangentSpace I₃ p)
    (r : ℝ) (v : TangentSpace I₃ p) : Prop :=
  ∃ a b : ℝ, a ≠ 0 ∧ v = a • (u + r • w) + b • A.X p

/-- Transported axis.
Divide a transported vector by the given factor. -/
def axis (A : Flow M) (t : ℝ) (p : M) (v : TangentSpace I₃ p) (a : ℝ) :=
  a⁻¹ • A.push t p v

/-- Normalization of a transported axis.
Use the actual length factor for a unit vector. -/
theorem len_axis (A : Flow M) (t : ℝ) (ha : 0 < a)
    (h : A.len (A.act t p) (A.push t p v) = a) :
    A.len (A.act t p) (A.axis t p v a) = 1 := by
  rw [axis,A.len_smul,abs_of_pos (inv_pos.mpr ha),h,inv_mul_cancel₀ ha.ne']

/-- Transport of the invariant axes.
The two normalized images remain on the strong lines. -/
theorem Axes.transport (h : A.Axes p u w) (t : ℝ) :
    A.Axes (A.act t p) (A.axis t p u (A.un t p)) (A.axis t p w (A.st t p)) := by
  obtain ⟨hu,hu',hw,hw'⟩ := h
  refine ⟨Submodule.smul_mem _ _ ((A.invariant t p u).2.mp hu),
    A.len_axis t (A.factor_pos A.unstable_line t p) ?_,
    Submodule.smul_mem _ _ ((A.invariant t p w).1.mp hw),
    A.len_axis t (A.factor_pos A.stable_line t p) ?_⟩
  · rw [A.factor_spec A.unstable_line t p _ hu,hu',mul_one]
    rfl
  · rw [A.factor_spec A.stable_line t p _ hw,hw',mul_one]
    rfl

/-- Choice of representative.
Adding a flow component and scaling by a nonzero number preserve slope. -/
theorem Slope.rescale (h : A.Slope p u w r v) (ha : a ≠ 0) (b : ℝ) :
    A.Slope p u w r (a • v + b • A.X p) := by
  obtain ⟨c,d,hc,rfl⟩ := h
  refine ⟨a*c,a*d+b,mul_ne_zero ha hc,?_⟩
  rw [smul_add,smul_smul,smul_smul,add_smul,add_assoc]

/-- Transport of slope.
Multiply by the second axis factor divided by the first. -/
theorem Slope.push (h : A.Slope p u w r v) (t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    A.Slope (A.act t p) (A.axis t p u a) (A.axis t p w b) (b/a*r) (A.push t p v) := by
  obtain ⟨c,d,hc,rfl⟩ := h
  have hx : A.push t p (A.X p) = A.X (A.act t p) := A.generator_invariant t p
  have he : a • ((b/a*r) • (b⁻¹ • A.push t p w)) = r • A.push t p w := by
    rw [smul_smul,smul_smul]
    congr 1
    field_simp
  refine ⟨c*a,d,mul_ne_zero hc ha.ne',?_⟩
  rw [map_add,map_smul,map_smul,map_add,map_smul,hx,mul_smul,axis,axis,
    smul_add a,smul_inv_smul₀ ha.ne',he]

/-- Unit vector on a line.
Normalize a spanning section at the chosen point. -/
theorem unit_section (A : Flow M) (p : M)
    {L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
    (hl : letI := A.smooth; LineField L) :
    ∃ v ∈ L p, A.len p v = 1 := by
  obtain ⟨U,v,_,hp,_,h⟩ := hl p
  obtain ⟨hv,hL⟩ := h p hp
  have hn := A.len_pos p hv
  have hv' : v p ∈ L p := by rw [hL]; exact Submodule.mem_span_singleton_self _
  refine ⟨(A.len p (v p))⁻¹ • v p,Submodule.smul_mem _ _ hv',?_⟩
  rw [A.len_smul,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']

/-- Existence of axes.
Choose the unit vectors separately on the two lines. -/
theorem axes_exists (A : Flow M) (p : M) :
    ∃ u w, A.Axes p u w := by
  obtain ⟨u,hu,hu'⟩ := A.unit_section p A.unstable_line
  obtain ⟨w,hw,hw'⟩ := A.unit_section p A.stable_line
  exact ⟨u,w,hu,hu',hw,hw'⟩

/-- Uniqueness of slope.
Apply the projection estimate to the difference of two representatives. -/
theorem Axes.unique (h : A.Axes p u w)
    (h₁ : A.Slope p u w a v) (h₂ : A.Slope p u w b v) : a = b := by
  let := A.metric
  obtain ⟨c,d,hc,hv⟩ := h₁
  obtain ⟨e,f,_,hv'⟩ := h₂
  obtain ⟨C,_,hs⟩ := A.projections
  have he : (c*a-e*b) • w + (c-e) • u + (d-f) • A.X p = 0 := by
    rw [sub_smul,sub_smul,sub_smul]
    have h₀ := hv.symm.trans hv'
    rw [smul_add,smul_add,smul_smul,smul_smul] at h₀
    exact (show _ = c • u + (c*a) • w + d • A.X p -
      (e • u + (e*b) • w + f • A.X p) by abel).trans (sub_eq_zero.mpr h₀)
  have h₃ := hs p _ (Submodule.smul_mem _ (c*a-e*b) h.2.2.1)
    _ (Submodule.smul_mem _ (c-e) h.1) (d-f)
  rw [he,A.len_smul,A.len_smul,h.2.2.2,h.2.1,show A.len p 0 = 0 from norm_zero] at h₃
  have hn := A.len_nonneg p ((d-f) • A.X p)
  have h₄ : |c-e| = 0 := by linarith [abs_nonneg (c-e),abs_nonneg (c*a-e*b)]
  have h₅ : |c*a-e*b| = 0 := by linarith [abs_nonneg (c*a-e*b)]
  have he' := sub_eq_zero.mp (abs_eq_zero.mp h₄)
  rw [← he'] at h₅
  exact mul_left_cancel₀ hc (sub_eq_zero.mp (abs_eq_zero.mp h₅))

end Flows.Anosov.Flow
