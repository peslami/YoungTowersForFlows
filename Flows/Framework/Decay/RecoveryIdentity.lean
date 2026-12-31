module

public import Flows.Framework.Decay.WindowEnlargement

/-! # Recovery at the constant test and at a Lipschitz test -/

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
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {a b q d : ℝ}
namespace Recovery
variable {P : ℕ → ℕ → Z → Profile X Y} {I : ℝ → (M → ℝ) → ℝ}

/-- Recovery identity.
The same profiles represent the stable observation at every
time and for every bounded measurable test. Each past integral
is taken before summing over the recovery depths. -/
def Identity (μ : Measure Z) (P : ℕ → ℕ → Z → Profile X Y)
    (ψ : BorelFlow M) (o : X × Y → M) (ν : Measure X) (I : ℝ → (M → ℝ) → ℝ) : Prop :=
  ∀ (t : ℝ) (g : M → ℝ) (L : ℝ), Measurable g → (∀ x, |g x| ≤ L) →
    let F := fun k e y => (P k e y).observe ψ o ν t g
    (∀ k e, e ≤ k → Integrable (F k e) μ) ∧ HasSum (level μ F) (I t g)

omit [MeasurableSpace Y] [MetricSpace X] [MetricSpace M] [BorelSpace M] in
/-- Mass cancellation from the constant test.
At the constant test the integral on each plaque is its mass.
The vanishing stable observation therefore cancels the masses. -/
theorem Identity.mass (h : Identity μ P ψ o ν I) (hz : I t (fun _ => 1) = 0) :
    let m := fun k e y => (P k e y).mass ν
    (∀ k e, e ≤ k → Integrable (m k e) μ) ∧ HasSum (level μ m) 0 := by
  have he (u : Profile X Y) : u.observe ψ o ν t (fun _ => 1) = u.mass ν := by
    simp [Profile.observe,Profile.mass]
  simpa only [he,hz] using h t (fun _ => 1) 1 measurable_const (fun _ => by simp)

/-- Stable observation bound.
The product estimates and recovery identity suffice once the
stable observation vanishes on the constant test. -/
theorem stable_bound (hw : w.Reference) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) (hμ : μ univ = 1) (γ : ℝ) (hK : 0 < K)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ Q : ℝ, 0 ≤ Q → ∀ q : ℝ, 1 ≤ q →
      ∀ P v I, Family μ P v γ K C c q → Identity μ P ψ o ν I →
      ∀ g, UnitLip g → ∀ t : ℝ, I t (fun _ => 1) = 0 →
      |I t g| ≤ A * w.windowSum ψ o ν γ Q g t q a (C+2) := by
  obtain ⟨A,a,hA,ha,he⟩ := family_bound hw ψ ho hn hμ γ hK hC hc
  refine ⟨A,a,hA,ha,fun Q hQ q hq P v I hf hi g hg t hz => ?_⟩
  obtain ⟨hm,hz'⟩ := hi.mass hz
  obtain ⟨hu,hs⟩ := hi t g 1 (hg.control.continuous one_pos).measurable
    (fun x => by simpa only [Real.norm_eq_abs] using hg.control.bound x)
  exact he Q hQ q hq P v hf g hg t _ hu hm hs hz'

end Recovery
end
end Flows.Framework
