module

public import Flows.Framework.Plaques.FixedKernel

/-! # Integrated displacement and mass of the collision layer -/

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
namespace Thickening.Kernel
variable {w : ℝ → ℝ}

/-- Integrated short-flight error. Integrate the layer test
against the unweighted plaque and use the bound on the density separately. -/
theorem flight_weighted [BorelSpace M] (hw : Kernel w δ ξ K) (hd : 0 < δ) (hB : 0 < B)
    (hg : HolderControl g 1 L) (hk : HolderControl k 1 (B/δ)) (hn : ∀ p, 0 ≤ k p)
    (h : ∀ p, (∀ s : ℝ, |s| ≤ δ → k (ψ.act s p) = 1) ∨
      (∀ s : ℝ, |s| ≤ δ → dist (ψ.act s p) p ≤ B*δ))
    (y : Y) (hm : Measurable F) (hN : 0 ≤ N) (hf : ∀ x, |F x| ≤ N) (t : ℝ) :
    |(∫ x, F x * g (ψ.act t (T.u (x,y))) ∂T.ν) -
      ∫ x, F x * average ψ w g t (T.u (x,y)) ∂T.ν| ≤
      N * (L * (B*δ + 2 * (∫ x, average ψ w k t (T.u (x,y)) ∂T.ν))) := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  have ho : Measurable fun x => T.u (x,y) :=
    T.unstable_origin.comp (measurable_id.prodMk measurable_const)
  obtain ⟨hg₁,hg₂⟩ := hw.test_average (ψ := ψ) hg t
  obtain ⟨hk₁,hk₂⟩ := hw.test_average (ψ := ψ) hk t
  have hi : Integrable (fun x => average ψ w k t (T.u (x,y))) T.ν :=
    (integrable_const (B/δ)).mono' (hk₁.comp ho).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hk₂ _)
  have ha (f : M → ℝ) (h₁ : Measurable f) (h₂ : ∀ p, |f p| ≤ L) :
      Integrable (fun x => F x * f (T.u (x,y))) T.ν := by
    refine (integrable_const (N*L)).mono' (hm.mul (h₁.comp ho)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hf _) (h₂ _) (abs_nonneg _) hN
  have he := ha (fun p => g (ψ.act t p)) ((hg.continuous one_pos).measurable.comp (ψ.time t))
    (fun p => by simpa using hg.bound (ψ.act t p))
  rw [← integral_sub he (ha _ hg₁ hg₂), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((integrable_const (B*δ)).add
    (hi.const_mul 2)).const_mul L |>.const_mul N) (Eventually.of_forall ?_)).trans_eq ?_
  · intro x
    rw [← mul_sub,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hf _) (hw.flight hd hB hg hn h t _) (abs_nonneg _) hN
  · simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const _)
      (hi.const_mul 2),integral_const,Measure.real,T.mass,ENNReal.toReal_one,one_smul]

/-- Thickened estimate with density scale. Keep the exact
interval exponent and the rate for the chosen plaque exponent. -/
theorem lip_decay (hw : Kernel w δ ξ K) (hs : δ ≤ 1) (hk : 0 < K)
    (hp : LipschitzPlaqueRate T μ ξ 2 A c) (hx : 0 < ξ) (hx' : ξ ≤ 1/2)
    (hγ : ξ ≤ γ) (y : Y) (hm : Measurable F) (hn : 0 < N) (hf : ∀ x, |F x| ≤ N)
    (hu : ∀ x z, |F x - F z| ≤ N * dist x z ^ γ)
    (hg : HolderControl g 1 L) (t : ℝ) :
    |(∫ x, F x * average ψ w g t (T.u (x,y)) ∂T.ν) -
      (∫ x, F x ∂T.ν) * (∫ p, g p ∂μ)| ≤ A * (N*K) * exp (-c*t) * L := by
  have he := hp _ _ (hw.regular hs hk y hm hn hf T.future.2.2.2 hx (by linarith) hγ hu)
    L g hg t
  rw [hw.profile_mass] at he
  simpa only [Profile.observe,profile,mul_assoc,integral_const_mul,average,mul_comm L (exp (-c*t))] using he

/-- Layer mass. Apply the average estimate with constant
density one to the layer cutoff. -/
theorem layer (hw : Kernel w δ ξ K) (hs : δ ≤ 1) (hk : 0 < K)
    (hp : LipschitzPlaqueRate T μ ξ 2 A c) (hx : 0 < ξ) (hx' : ξ ≤ 1/2)
    (y : Y) (hg : HolderControl k 1 (B/δ)) (hi : (∫ p, k p ∂μ) ≤ B*δ) (t : ℝ) :
    (∫ x, average ψ w k t (T.u (x,y)) ∂T.ν) ≤ B*δ + A*K * exp (-c*t) * (B/δ) := by
  have he := hw.lip_decay hs hk hp hx hx' le_rfl y (F := fun _ => 1) measurable_const
    one_pos (by simp) (fun x z => by simp; positivity) hg t
  simp only [one_mul,integral_const,Measure.real,T.mass,ENNReal.toReal_one,one_smul] at he
  linarith only [(abs_le.mp he).2,hi]

end Thickening.Kernel
end Flows.Framework
