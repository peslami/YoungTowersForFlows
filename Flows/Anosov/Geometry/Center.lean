module

public import Flows.Anosov.Geometry.Field
public import Flows.Anosov.Geometry.Margin

/-! # Contraction at the invariant slope -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Normal
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {u w : TangentSpace I₃ p} {b d : Chart M} {a c t η C : ℝ}
    {L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}

/-- Graph conditions at the invariant line.
Require local regularity and the two contraction bounds at the invariant slope. -/
def Center (A : Flow M) (L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x))
    (η C t : ℝ) : Prop :=
  ∀ p b d, Smooth b → Smooth d → Aligned A b L K p → Aligned A d L K (A.act t p) →
    let s := field A L b p
    let f := expression A b d t
    let l := |deriv (fun r => f (b p,r)) s|
    field A L d (A.act t p) = f (b p,s) ∧
      ContDiffAt ℝ 2 f (b p,s) ∧ l < 1/4 ∧ Contracts η (C*l) (A.backNorm t p)

/-- Center estimate.
Apply the projective derivative bounds at zero slope in invariant axes. -/
theorem center (A : Flow M) (hC : 0 < C) (hL : letI := A.smooth; LineField L)
    (h : ∀ p, ∃ (u w : TangentSpace I₃ p) (a c : ℝ),
      u ∈ L p ∧ A.len p u = 1 ∧ w ∈ K p ∧ A.len p w = 1 ∧
      A.axis t p u a ∈ L (A.act t p) ∧ A.len (A.act t p) (A.axis t p u a) = 1 ∧
      A.axis t p w c ∈ K (A.act t p) ∧ A.len (A.act t p) (A.axis t p w c) = 1 ∧
      0 < a ∧ 0 < c ∧ 40*c/a < 1/4 ∧ Contracts η (C*40*c/a) (A.backNorm t p)) :
    Center A L K η C t := by
  intro p b d hb hd hx hy
  obtain ⟨u,w,a,c,hu,hn,hw,hm,hu',hn',hw',hm',ha,hc,hl,hk⟩ := h p
  have h₀ : Close (plane A b p u) (plane A b p w) :=
    ⟨hx.2.2.1 _ hu hn,hx.2.2.2 _ hw hm⟩
  have h₁ : Close (plane A d (A.act t p) (A.axis t p u a))
      (plane A d (A.act t p) (A.axis t p w c)) :=
    ⟨hy.2.2.1 _ hu' hn',hy.2.2.2 _ hw' hm'⟩
  have hr : |(0:ℝ)| < 1 := by norm_num
  have hr' : |c/a*0| ≤ 1 := by simp
  have he : (fun r => expression A b d t (b p,r)) = action A b d t p := by
    funext r
    simp only [expression,b.left_inv hx.1]
  dsimp only
  rw [he,field_ratio hL hu hn w,field_ratio hL hu' hn' (A.axis t p w c)]
  refine ⟨?_,cone_regular hb hd hx.1 hy.1 hx.2.1 hy.2.1 h₀ h₁ hr.le hr' ha hc,
    (action_deriv hb hx.1 hx.2.1 hy.2.1 h₀ h₁ hr hr' ha hc).2.trans_lt hl,
    (estimate hC hb hx.1 hx.2.1 hy.2.1 h₀ h₁ hr hr' ha hc hk).2⟩
  rw [show expression A b d t (b p,ratio _ _ 0) =
    action A b d t p (ratio (plane A b p u) (plane A b p w) 0) from congrFun he _,
    intertwine hb hx.1 hx.2.1 hy.2.1 h₀ hr.le ha hc,mul_zero]

/-- Common center estimates.
Choose one time magnitude for the unstable field forward and the stable field backward. -/
theorem centers (A : Flow M) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ C : ℝ, 0 < C →
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ Center A A.unstable A.stable η C n ∧
      Center A A.stable A.unstable η C (-n) := by
  obtain ⟨η,he,he',h⟩ := A.contracted_coefficients
  refine ⟨η,he,he',fun C hC => ?_⟩
  filter_upwards [h (C*40) (by positivity),A.slope_limit 40 (1/4) (by norm_num)]
    with n hn hs
  refine ⟨hn.1,center A hC A.unstable_line ?_,center A hC A.stable_line ?_⟩
  · intro p
    obtain ⟨u,w,hu⟩ := A.axes_exists p
    have ht := hu.transport n
    exact ⟨u,w,A.un n p,A.st n p,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,
      ht.1,ht.2.1,ht.2.2.1,ht.2.2.2,A.factor_pos A.unstable_line n p,
      A.factor_pos A.stable_line n p,by
        rw [mul_div_assoc,mul_comm]
        exact (le_abs_self _).trans_lt (hs p 40 (by norm_num)).1,(hn.2 p).1⟩
  · intro p
    obtain ⟨u,w,hu⟩ := A.axes_exists p
    have ht := hu.transport (-n)
    exact ⟨w,u,A.st (-n) p,A.un (-n) p,hu.2.2.1,hu.2.2.2,hu.1,hu.2.1,
      ht.2.2.1,ht.2.2.2,ht.1,ht.2.1,A.factor_pos A.stable_line (-n) p,
      A.factor_pos A.unstable_line (-n) p,by
        rw [mul_div_assoc,mul_comm]
        exact (le_abs_self _).trans_lt (hs p 40 (by norm_num)).2,(hn.2 p).2⟩

end Flows.Anosov.Flow.Normal
