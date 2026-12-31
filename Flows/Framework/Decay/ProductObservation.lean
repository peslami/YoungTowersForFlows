module

public import Flows.Framework.Decay.RecoverySeries

/-! # A recovered observation compared with the common reference -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology

variable [MeasurableSpace Y] [MeasurableSpace M] {ψ : BorelFlow M} {o : X × Y → M}
    {ν : Measure X} {g : M → ℝ}
variable [MetricSpace X] [MetricSpace M] [BorelSpace M] {w : Profile X Y}
    {C c ξ t : ℝ}
namespace Profile

/-- Product observation estimate.
The prefactor is uniform in the past, the product and the scale.
The window suprema keep the same test and allow all shifts
within the chosen radius. -/
theorem Reference.product_observation (hw : w.Reference) (ψ : BorelFlow M)
    (ho : Measurable o) (hn : ν univ = 1) (γ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ Q : ℝ, 0 ≤ Q → ∀ C K p R : ℝ,
      0 < C → 0 ≤ K → 1 ≤ R → C*p+2 ≤ R →
      ∀ (u : Profile X Y) (H : X → ℝ) (f : ℝ → ℝ) (hf : SobolevLine f),
        u.ProductBounds H f γ K C p → hf.normH1 ≤ C*Real.exp (C*p) →
        ∀ g, UnitLip g → ∀ t : ℝ,
        |u.observe ψ o ν t g - u.mass ν * (w.output Q 0).observe ψ o ν t g| ≤
          A*K*R^2 * ∑' i, Recovery.coefficient C p i ‖hf.finite.toLp f‖ *
            w.localWindow ψ o ν γ Q g i t R := by
  obtain ⟨A,ha,hs⟩ := hw.scaled_local ψ ho hn γ
  obtain ⟨B,_,hb⟩ := w.local_bounds ψ ho hn
  refine ⟨A,ha,fun Q hq C K p R hc hk hr hp u H f hf hu hsob g hg t => ?_⟩
  have he := u.centered_series w ψ ho hn t (hg.control.continuous one_pos).measurable
    (L := 1) (fun x => by simpa only [Real.norm_eq_abs] using hg.control.bound x) hq
  let W (i : ℕ) := w.localWindow ψ o ν γ Q g i t R
  have hn' (i) : 0 ≤ W i := local_nonneg _ _ _ _ _ _ _ _ _ _
  have hu' (i) : W i ≤ B := (hb Q hq γ g hg i t R).1
  refine Recovery.compare he (Recovery.summable hc (norm_nonneg _) hn' hu' p) ?_
  intro i
  let b := Recovery.coefficient C p i ‖hf.finite.toLp f‖
  have hb' : 0 ≤ b := by unfold b Recovery.coefficient; positivity
  obtain ⟨h₁,h₂⟩ := hu.bounds hf hsob hq i
  have ht := hs Q hq R hr (u.scaleInput Q i) (K*b) (mul_nonneg hk hb')
    (fun x s h => hu.vanish hq i x s (hp.trans h)) h₁ h₂ g hg i t
  exact ht.trans_eq (by unfold b; ring)

end Profile
end
end Flows.Framework
