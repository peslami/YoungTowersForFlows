module

public import Flows.Framework.Plaques.FixedWeighted

/-! # The radius and rate for one fixed time -/

@[expose] public section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
noncomputable section
namespace Flows.Framework
open Thickening
variable {X Y M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
    {μ : Measure M} {A B L K ξ γ α δ t c : ℝ} {g k : M → ℝ}
variable {ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {N : ℝ} {F : X → ℝ}

/-- Choice of radius. The height loss times exponential
decay is exactly the square of the radius. -/
theorem fixed_radius (hc : 0 < c) (hx : 0 < ξ) (ht : 0 ≤ t) :
    let δ := exp (-c*t/(5/2+ξ))
    0 < δ ∧ δ ≤ 1 ∧ δ^(-(1/2:ℝ)-ξ) * exp (-c*t) = δ^2 := by
  have he : 0 < 5/2+ξ := by positivity
  refine ⟨exp_pos _,exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht) he.le),?_⟩
  rw [← Real.exp_mul,← exp_add,sq,← exp_add]
  congr 1
  field_simp
  ring

/-- Lipschitz estimate at the balanced scale. The
constant in front of the radius is independent of the past and the tests. -/
theorem LipschitzPlaqueRate.at_radius (hp : LipschitzPlaqueRate T μ ξ 2 A c)
    (hB : FixedLayer ψ μ B) (hA : 0 < A) (hx : 0 < ξ) (hx' : ξ ≤ 1/2) (hγ : ξ ≤ γ)
    (y : Y) (hf : HolderControl F γ N) (hg : HolderControl g 1 L)
    (hd : 0 < δ) (hs : δ ≤ 1) (he : δ^(-(1/2:ℝ)-ξ) * exp (-c*t) = δ^2) :
    |(∫ x, F x * g (ψ.act t (T.u (x,y))) ∂T.ν) -
      (∫ x, F x ∂T.ν) * (∫ p, g p ∂μ)| ≤ (3*B+2*A*B+A) * δ * N * L := by
  let _ := T.phase_borel
  let _ := T.future.1
  have hN := hf.nonneg
  rcases hN.eq_or_lt with heq|hn
  · have h0 : F = 0 := funext fun x => norm_le_zero_iff.mp ((hf.bound x).trans heq.ge)
    simp [h0,← heq]
  obtain ⟨k,hk,hk',hi,hu⟩ := hB.test δ hd hs
  have hw := interval_kernel hd hs hx hx'
  have hk₀ : 0 < δ^(-(1/2:ℝ)-ξ) := by positivity
  have hm := (hf.continuous (hx.trans_le hγ)).measurable
  have hl : (∫ x, average ψ (interval δ) k t (T.u (x,y)) ∂T.ν) ≤ B*δ + A*B*δ := by
    refine (hw.layer hs hk₀ hp hx hx' y hk hi t).trans_eq ?_
    rw [mul_assoc A _ (exp _),he]
    field_simp
  have h₁ := hw.flight_weighted hd hB.pos hg hk hk' hu (T := T) y hm hN
    (fun x => by simpa using hf.bound x) t
  have h₂ := hw.lip_decay hs hk₀ hp hx hx' hγ y hm hn
    (fun x => by simpa using hf.bound x)
    (fun x z => by simpa using hf.variation x z) hg t
  have hL := hg.nonneg
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [mul_assoc A (N*_) (exp _),mul_assoc N _ (exp _),he]
  have hb : δ^2 ≤ δ := by nlinarith
  calc
    _ ≤ N * (L * (B*δ + 2 * (B*δ + A*B*δ))) + A * (N*δ) * L := by gcongr
    _ = _ := by ring

end Flows.Framework
