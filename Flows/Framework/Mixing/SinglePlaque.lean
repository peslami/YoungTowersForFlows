module

public import Flows.Framework.Mixing.ThickDecay

/-! # Equidistribution on individual unstable plaques -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
universe v
variable [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} {σ : SignedMeasure M} {C A a c δ : ℝ}
variable {μ : Measure M} {P d q t : ℝ} {g : M → ℝ}
namespace Thickening
variable {ξ γ N : ℝ} {k : ℝ → ℝ} {F : X → ℝ}

omit [MeasurableSpace X] in
/-- Continuity of a Hölder density. No separate
measurability assumption on the future density is needed. -/
theorem continuous_density (hγ : 0 < γ)
    (hu : ∀ x z, |F x - F z| ≤ N * dist x z ^ γ) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Tendsto (fun x => N * dist x z ^ γ) (nhds z) (nhds 0) := by
    have hc : ContinuousAt (fun x => N * dist x z ^ γ) z :=
      continuousAt_const.mul ((continuousAt_id.dist continuousAt_const).rpow_const
        (.inr hγ.le))
    simpa [ContinuousAt,Real.zero_rpow hγ.ne'] using hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => dist_nonneg) (fun x => by rw [Real.dist_eq]; exact hu x z)

/-- Balancing the scale. Choosing half the
exponential rate makes the two time factors equal. -/
theorem balance (N L P d t : ℝ) :
    let δ := Real.exp (-(d/2)*t)
    N * (L*δ) + P * (N*δ⁻¹) * L * Real.exp (-d*t) =
      (1+P) * L * Real.exp (-(d/2)*t) * N := by
  intro δ
  have he : Real.exp (-d*t) = δ*δ := by
    unfold δ
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  have hd : 0 < δ := Real.exp_pos _
  change _ = (1+P)*L*δ*N
  field_simp

end Thickening

open Thickening

/-- Single plaques given regular profile decay.
The estimate uses any common upper bound for the supremum norm
and the Hölder seminorm. In particular their sum is admissible.
The constants are uniform over the past coordinate. -/
theorem single_plaque_of_decay {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hp : ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ PlaqueRate T μ ξ 2 P d) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧
    ∀ (y : Y) (F : X → ℝ) (N : ℝ), 0 ≤ N → (∀ x, |F x| ≤ N) →
      (∀ x z, |F x - F z| ≤ N * dist x z ^ γ) →
      ∀ L g, FlowTest ψ L g → ∀ t : ℝ, 0 ≤ t →
        |(∫ x, F x * g (ψ.act t (T.u (x,y))) ∂T.ν) -
          (∫ x, F x ∂T.ν) * (∫ p, g p ∂μ)| ≤ P * L * Real.exp (-d*t) * N := by
  let ξ := min γ (1/2)
  have hx : 0 < ξ := lt_min hγ (by norm_num)
  obtain ⟨P,d,hP,hd,h⟩ := hp ξ hx ((min_le_left _ _).trans hγ')
  refine ⟨1+P,d/2,by positivity,half_pos hd,?_⟩
  intro y F N hn hf hu L g hg t ht
  rcases hn.eq_or_lt with he | hn
  · subst N
    have hz : F = fun _ => 0 := funext fun x => abs_nonpos_iff.mp (hf x)
    simp [hz]
  let _ := T.future.1
  have hm := (continuous_density hγ hu).measurable
  have hs : Real.exp (-(d/2)*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  exact (at_scale (Real.exp_pos _) hs h hP hx (min_le_right _ _) (min_le_left _ _)
    y hm hn hf hu hg ht).trans_eq (balance N L P d t)

end Flows.Framework
