import Flows.Billiards3D.Towers.JoinInvertible

/-! # Extension at exceptional pasts and contraction on the support -/

open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {k : ℕ}
namespace Block
variable {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} (A : Block S) {H : A.I × A.J → ℝ} {L l : ℝ}
    (R : Steps S) [MetricSpace A.I] [SecondCountableTopology A.I]

/-- Constant extension on exceptional pasts.
The contraction constant is unchanged and now applies to every past. -/
theorem extension (hT : T.FiniteHorizon) (h₁ : A.Q1 H L) (hL : 0 < L)
    (h₃ : A.Spaced k) (u : A.first.support) (hl : 0 ≤ l)
    (hc : ∀ y, (∀ x, 1 ≤ A.hit R.prev (x,y)) →
      ∀ x x', dist (A.revisit R.prev (x,y)).1 (A.revisit R.prev (x',y)).1 ≤ l * dist x x') :
    ∃ D : Set A.J, MeasurableSet D ∧ (∀ᵐ y ∂A.second, y ∈ D) ∧
      ∀ x x' y, dist (A.retreat R u D (x,y)).1 (A.retreat R u D (x',y)).1 ≤
        l * dist x x' := by
  have h (y : A.J) (hy : ∀ x, 1 ≤ A.hit R.prev (x,y)) :
      LipschitzWith (⟨l,hl⟩ : ℝ≥0) (fun x => (A.revisit R.prev (x,y)).1) :=
    LipschitzWith.of_dist_le_mul (hc y hy)
  obtain ⟨D,hm,hd,hD⟩ := A.full_predecessor R hT h₁ hL h₃ (fun y hy => (h y hy).continuous)
  refine ⟨D,hm,hd,fun x x' y => ?_⟩
  by_cases hy : y ∈ D
  · obtain ⟨hp,hx⟩ := hD y hy
    change dist (A.includePair (A.retreat R u D (x,y))).1
      (A.includePair (A.retreat R u D (x',y))).1 ≤ l * dist x x'
    rw [A.retreat_val R u D (x,y) hy (hx x x.property),
      A.retreat_val R u D (x',y) hy (hx x' x'.property)]
    exact hc y hp x x'
  simp only [retreat,hy,ite_false,dist_self]
  exact mul_nonneg hl dist_nonneg

end Block

namespace Coded
open Motion
variable {hT : T.FiniteHorizon} {z : Orbit T} {β C lam γ L : ℝ} {n₀ N : ℕ}
    (p : Coded (periodic hT) z β n₀ N C lam) (R : Steps (periodic hT))

/-- Contraction of the supported predecessor. -/
theorem supported_contraction (hγ : 0 < γ) {H : p.block.I × p.block.J → ℝ}
    (h₁ : p.block.Q1 H L) (hL : 0 < L) (h₃ : p.block.Spaced k) (hk : 1 ≤ k) :
    letI := p.futureMetric hγ
    ∀ u : p.block.first.support, ∃ D : Set p.block.J, MeasurableSet D ∧
      (∀ᵐ y ∂p.block.second, y ∈ D) ∧
      ∀ x x' y, dist (p.block.retreat R u D (x,y)).1 (p.block.retreat R u D (x',y)).1 ≤
        exp (-γ*k) * dist x x' := by
  let := p.futureMetric hγ
  have := p.future_compact hγ
  intro u
  exact p.block.extension R hT h₁ hL h₃ u (exp_pos _).le
    (p.backward_lip R hγ h₁ h₃ hk u)

end Coded
end Flows.Billiards3D.Section
