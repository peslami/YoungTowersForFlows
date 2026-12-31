import Flows.Billiards3D.Rectangles.DensLiteral

/-! # DensNormalizedQ6 -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam : ℝ} {n₀ N n : ℕ}
    (d : Coded S z β n₀ N C lam)

/-- The normalized density in Q1 can be chosen
so that the third Q6 bound holds everywhere. The initial bound
is imposed almost everywhere separately at each depth. -/
theorem normalize_q6 {A : ℝ} {r : ℕ → ℝ} {H : d.block.I × d.block.J → ℝ}
    (hA : 1 ≤ A) (h₁ : d.block.Q1 H A) (hr : ∀ n, 0 ≤ r n) (ht : Tendsto r atTop (𝓝 0))
    (he : ∀ n : ℕ, ∀ᵐ x ∂d.block.first, ∀ᵐ u ∂d.block.first, ∀ᵐ y ∂d.block.second,
      ∀ᵐ v ∂d.block.second, Agree (d.block.orbitAt (x,y)) (d.block.orbitAt (u,v))
        (Icc 0 (n:ℤ)) → |H (x,y)*H (u,v)/(H (x,v)*H (u,y))-1| ≤ r n) :
    ∃ G : d.block.I × d.block.J → ℝ, d.block.Q1 G A ∧
      G =ᵐ[d.block.first.prod d.block.second] H ∧
      ∀ x u (n : ℕ), (∃ y, Agree (d.block.orbitAt (x,y)) (d.block.orbitAt (u,y)) (Icc 0 n)) →
        ∀ y v, |G (x,y)*G (u,v)/(G (x,v)*G (u,y))-1| ≤ 4*A^5*r n := by
  obtain ⟨ha,hb,hf,hs,hm,hc,hd,hx,hy⟩ := h₁
  have : IsFiniteMeasure d.block.first := ⟨by rw [hf]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure d.block.second := ⟨by rw [hs]; exact ENNReal.one_lt_top⟩
  have hq : ∀ n, ∀ᵐ x ∂d.block.first, ∀ᵐ u ∂d.block.first,
      d.prefixData.key n x = d.prefixData.key n u → ∀ᵐ y ∂d.block.second, ∀ᵐ v ∂d.block.second,
        |H (x,y)*H (u,v)/(H (x,v)*H (u,y))-1| ≤ r n := by
    intro n
    filter_upwards [he n] with x h
    filter_upwards [h] with u h' hk
    filter_upwards [h'] with y h''
    filter_upwards [h''] with v h'''
    exact h''' ((d.prefix_iff _ _ _ _ _).mp hk)
  obtain ⟨G,hG,hbG,heG,hxG,hyG,h₃⟩ :=
    Density.upgrade hf hs hr ht hm hA hc hx hy hq
  refine ⟨G,⟨ha,hb,hf,hs,hG,hbG,hd.trans (withDensity_congr_ae ?_),hxG,hyG⟩,
    heG,fun x u n h => ?_⟩
  · filter_upwards [heG] with p hp
    exact congrArg ENNReal.ofReal hp.symm
  obtain ⟨y,h⟩ := h
  exact h₃ n x u ((d.prefix_iff _ _ _ _ _).mpr h)

end Flows.Billiards3D.Section.Coded
