module

public import Flows.Framework.Decay.ReplacementStep

/-! # Representatives of recovered families -/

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

omit [MeasurableSpace Y] [MetricSpace M] [BorelSpace M] in
/-- A common version on the past space.
A family satisfying the product estimates almost everywhere
can be assigned the data of one good past on the exceptional set.
The same change works simultaneously for all tests and times. -/
theorem repair (hμ : μ univ = 1) {v : ℕ → ℕ → Z → ℝ}
    (hi : Identity μ P ψ o ν I)
    (hv : ∀ k e, e ≤ k → Integrable (v k e) μ)
    (hs : ∀ k, level μ v k ≤ C*Real.exp (-c*(q+k)))
    (hp : ∀ᵐ y ∂μ, ∀ k e, e ≤ k →
      ∃ (H : X → ℝ) (f : ℝ → ℝ) (hf : SobolevLine f),
        (P k e y).ProductBounds H f γ K C (q+k) ∧
        hf.normH1 ≤ C*Real.exp (C*(q+k)) ∧ v k e y = ‖hf.finite.toLp f‖) :
    ∃ P' v', Family μ P' v' γ K C c q ∧ Identity μ P' ψ o ν I := by
  classical
  have hm : μ ≠ 0 := by
    intro h
    simp [h] at hμ
  let _ : NeZero μ := ⟨hm⟩
  let G := fun y => ∀ k e, e ≤ k →
      ∃ (H : X → ℝ) (f : ℝ → ℝ) (hf : SobolevLine f),
        (P k e y).ProductBounds H f γ K C (q+k) ∧
        hf.normH1 ≤ C*Real.exp (C*(q+k)) ∧ v k e y = ‖hf.finite.toLp f‖
  obtain ⟨y₀,hy₀⟩ := hp.exists
  let ρ (y : Z) := if G y then y else y₀
  have he : ∀ᵐ y ∂μ, ρ y = y := hp.mono fun y hy => ite_eq_left hy
  have hg (y) : G (ρ y) := by
    unfold ρ
    split
    · assumption
    exact hy₀
  have hl (F : ℕ → ℕ → Z → ℝ) :
      level μ (fun k e y => F k e (ρ y)) = level μ F := by
    funext k
    exact Finset.sum_congr rfl fun e _ => integral_congr_ae
      (he.mono fun y hy => congrArg (F k e) hy)
  refine ⟨fun k e y => P k e (ρ y),fun k e y => v k e (ρ y),
    ⟨fun k e h => (hv k e h).congr (he.mono fun y hy => congrArg (v k e) hy.symm),
      fun k => by rw [hl v]; exact hs k,fun k e h y => hg y k e h⟩,?_⟩
  intro t g L hM hb
  obtain ⟨hint,hseries⟩ := hi t g L hM hb
  let F := fun k e y => (P k e y).observe ψ o ν t g
  refine ⟨fun k e h => (hint k e h).congr (he.mono fun y hy => congrArg (F k e) hy.symm),?_⟩
  exact (hl F).symm ▸ hseries

end Recovery
end
end Flows.Framework
