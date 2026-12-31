import Flows.Billiards3D.Rectangles.DensIntegrated

/-! # DensUpgrade -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Density
variable {X Y K : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {H : X × Y → ℝ} {r : ℕ → ℝ}
    {P : Prefix X K} {C t : ℝ}

/-- Pass from the almost-everywhere exchange
estimate at each depth to one normalized representative for all
depths and every quadruple. -/
theorem upgrade [Countable K] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ univ = 1) (hν : ν univ = 1) (hr : ∀ n, 0 ≤ r n)
    (ht : Tendsto r atTop (𝓝 0)) (hH : Measurable H) (hC : 1 ≤ C)
    (hb : ∀ p, C⁻¹ ≤ H p ∧ H p ≤ C)
    (hx : ∀ x, ∫ y, H (x,y) ∂ν = 1) (hy : ∀ y, ∫ x, H (x,y) ∂μ = 1)
    (hf : ∀ n, ∀ᵐ x ∂μ, ∀ᵐ u ∂μ, P.key n x = P.key n u →
      ∀ᵐ y ∂ν, ∀ᵐ v ∂ν, |H (x,y)*H (u,v)/(H (x,v)*H (u,y))-1| ≤ r n) :
    ∃ G : X × Y → ℝ, Measurable G ∧ (∀ p, C⁻¹ ≤ G p ∧ G p ≤ C) ∧
      G =ᵐ[μ.prod ν] H ∧ (∀ x, ∫ y, G (x,y) ∂ν = 1) ∧
      (∀ y, ∫ x, G (x,y) ∂μ = 1) ∧
      ∀ n x u, P.key n x = P.key n u → ∀ y v,
        |G (x,y)*G (u,v)/(G (x,v)*G (u,y))-1| ≤ 4*C^5*r n := by
  have hs : ∀ᵐ x ∂μ, P.SectionBound μ ν H (fun n => r n*(C*C)) x := by
    filter_upwards [ae_all_iff.mpr hf] with x ha
    intro n
    filter_upwards [ha n] with u hu he
    filter_upwards [hu he] with y hv
    exact integrated hν hH hC hb hx hv
  have hl := ht.mul_const (C*C)
  rw [zero_mul] at hl
  obtain ⟨G,hm,hd,he,h₁,h₂,h₃⟩ :=
    Prefix.Family.normalized hμ (fun n => mul_nonneg (hr n) (mul_self_nonneg C))
      hl hH hC hb hx hy hs
  refine ⟨G,hm,hd,he,h₁,h₂,fun n x u hk y v => ?_⟩
  have hp := (inv_nonneg.mpr (zero_le_one.trans hC)).trans (hd (u,v)).1
  exact (quotient hC (hd (x,v)).1 (hd (u,y)).1 (hd (u,y)).2 hp (hd (u,v)).2
    (h₃ n x u hk y) (h₃ n x u hk v)).trans (by ring_nf; exact le_rfl)

end Flows.Billiards3D.Section.Density
