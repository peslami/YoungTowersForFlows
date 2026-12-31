module

public import Flows.Anosov.Geometry.Projective

/-! # Contraction in aligned projective charts -/

@[expose] public section
open Manifold Bundle Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Normal
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {u w : TangentSpace I₃ p} {b d : Chart M} {C η t r a c : ℝ}

/-- Derivative contraction in a chart.
Allow a common scaling constant in the slope derivative bound. -/
def Estimate (A : Flow M) (η C : ℝ) (b d : Chart M) (t : ℝ) (p : M)
    (u w : TangentSpace I₃ p) (r : ℝ) : Prop :=
  let s := ratio (plane A b p u) (plane A b p w) r
  DifferentiableAt ℝ (action A b d t p) s ∧
    Contracts η (C * |deriv (action A b d t p) s|) (A.backNorm t p)

/-- Transfer of both contraction estimates.
Multiply the derivative bound by the inverse norm and its fractional power. -/
theorem estimate (hC : 0 < C) (hb : Smooth b) (hp : p ∈ b.source)
    (hX : (coords b p (A.X p)).2 ≠ 0)
    (hX' : (coords d (A.act t p) (A.X (A.act t p))).2 ≠ 0)
    (h : Close (plane A b p u) (plane A b p w))
    (h' : Close (plane A d (A.act t p) (A.axis t p u a))
      (plane A d (A.act t p) (A.axis t p w c)))
    (hr : |r| < 1) (hr' : |c/a*r| ≤ 1) (ha : 0 < a) (hc : 0 < c)
    (hk : Contracts η (C*40*c/a) (A.backNorm t p)) :
    Estimate A η C b d t p u w r := by
  obtain ⟨hd,hl⟩ := action_deriv hb hp hX hX' h h' hr hr' ha hc
  have h₁ := mul_le_mul_of_nonneg_left hl hC.le
  rw [← mul_div_assoc,← mul_assoc] at h₁
  have h₂ := A.backNorm_nonneg t p
  have h₃ := mul_le_mul_of_nonneg_right h₁ h₂
  exact ⟨hd,h₃.trans_lt hk.1,(mul_le_mul_of_nonneg_right h₃
    (Real.rpow_nonneg h₂ η)).trans_lt hk.2⟩

/-- Uniform contraction in aligned frames.
A single exponent and time threshold work in both directions. -/
theorem both (A : Flow M) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ C : ℝ, 0 < C →
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ p, ∀ u w, A.Axes p u w → ∀ r : ℝ, |r| < 1 →
    ∀ b d : Chart M, Smooth b →
      (Aligned A b A.unstable A.stable p →
        Aligned A d A.unstable A.stable (A.act n p) → Estimate A η C b d n p u w r) ∧
      (Aligned A b A.stable A.unstable p →
        Aligned A d A.stable A.unstable (A.act (-n) p) → Estimate A η C b d (-n) p w u r) := by
  obtain ⟨η,he,he',h⟩ := A.contracted_coefficients
  refine ⟨η,he,he',fun C hC => ?_⟩
  filter_upwards [h (C*40) (by positivity),A.slope_limit 1 1 zero_lt_one] with n hn hs
  refine ⟨hn.1,?_⟩
  intro p u w hu r hr b d hb
  constructor
  · intro h₁ h₂
    have ht := hu.transport n
    apply estimate hC hb h₁.1 h₁.2.1 h₂.2.1 _ _ hr (hs p r hr.le).1.le
      (A.factor_pos A.unstable_line n p) (A.factor_pos A.stable_line n p) (hn.2 p).1
    · exact ⟨h₁.2.2.1 _ hu.1 hu.2.1,h₁.2.2.2 _ hu.2.2.1 hu.2.2.2⟩
    · exact ⟨h₂.2.2.1 _ ht.1 ht.2.1,h₂.2.2.2 _ ht.2.2.1 ht.2.2.2⟩
  · intro h₁ h₂
    have ht := hu.transport (-n)
    apply estimate hC hb h₁.1 h₁.2.1 h₂.2.1 _ _ hr (hs p r hr.le).2.le
      (A.factor_pos A.stable_line (-n) p) (A.factor_pos A.unstable_line (-n) p) (hn.2 p).2
    · exact ⟨h₁.2.2.1 _ hu.2.2.1 hu.2.2.2,h₁.2.2.2 _ hu.1 hu.2.1⟩
    · exact ⟨h₂.2.2.1 _ ht.2.2.1 ht.2.2.2,h₂.2.2.2 _ ht.1 ht.2.1⟩

end Flows.Anosov.Flow.Normal
