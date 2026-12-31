import Flows.Billiards3D.Landing.FrontNormalized

/-! # Returning to the original front weight -/

open Billiard3D MeasureTheory Set Filter Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion FlightLayer
variable {T : Table} {h : T.FiniteHorizon} {d g : Phase T → ℝ} {δ α L : ℝ}

variable {P : Params} {ℓ : StdPair} {f : E3 × E3 → ℝ} {K N A c t : ℝ}

/-- Cancellation of the boundary normalization. -/
theorem RepresentsFront.tests {σ : SignedMeasure (Phase T)}
    (hr : RepresentsFront h ℓ f σ) (hs : Starts T P ℓ)
    (he : ∀ L g, FlowTest (flow h) L g →
      |signedTest σ (g ∘ (flow h).act t) - σ univ * (∫ p, g p ∂vol h)| ≤ A*L*exp (-c*t)) :
    TestBound h ℓ.meas (observeAt h t) f (A*(1+ℓ.bdry)*exp (-c*t)) := by
  intro L g hg
  have hR := hs.pre.std.toIsGenStdPair.bdry_nonneg
  have hm := hr (fun _ => 1) measurable_const (by simp)
  simp only [signedTest_one,mul_one] at hm
  have hw := hr (g ∘ (flow h).act t) (hg.measurable.comp ((flow h).time t))
    (fun _ => hg.bound _)
  simp only [Function.comp_apply] at hw
  unfold observeAt
  rw [← hw,← hm,mul_assoc (1+ℓ.bdry) (σ univ),← mul_sub,abs_mul,
    abs_of_nonneg (show 0 ≤ 1+ℓ.bdry by positivity)]
  exact (mul_le_mul_of_nonneg_left (he L g hg) (by positivity : 0 ≤ 1+ℓ.bdry)).trans_eq
    (by ring)

/-- Rescaling a weight on the leaf.
A weight of norm zero need only vanish on the leaf. -/
theorem front_tests_of_unit
    (hu : ∀ ℓ : StdPair, Starts T P ℓ → Lip K ℓ →
      ∀ f : E3 × E3 → ℝ, HolderControl (fun x : ℓ.leaf => f x) P.γ 1 →
        ∀ t : ℝ, 0 ≤ t → TestBound h ℓ.meas (observeAt h t) f
          (A*(1+ℓ.bdry)*exp (-c*t))) : FrontTests h P K A c := by
  intro ℓ hs hl f N hf t ht L g hg
  rcases hf.nonneg.eq_or_lt with hN|hN
  · obtain ⟨_,_,hb⟩ := hs.weight hf
    have hz : f =ᵐ[ℓ.meas] fun _ => 0 :=
      hb.mono fun x hx => abs_nonpos_iff.mp (hx.trans hN.ge)
    have hz' : (fun x => f x * g (observeAt h t x)) =ᵐ[ℓ.meas] fun _ => 0 := by
      filter_upwards [hz] with x hx
      simp [hx]
    rw [integral_congr_ae hz,integral_congr_ae hz']
    simp [← hN]
  have hw : HolderControl (fun x : ℓ.leaf => f x / N) P.γ 1 := by
    refine ⟨zero_le_one,fun x => ?_,fun x y => ?_⟩
    · rw [norm_div,Real.norm_of_nonneg hN.le]
      exact (div_le_one hN).mpr (hf.bound x)
    rw [← sub_div,norm_div,Real.norm_of_nonneg hN.le,one_mul,div_le_iff₀ hN,mul_comm]
    exact hf.variation x y
  have he := hu ℓ hs hl (fun x => f x / N) hw t ht L g hg
  simp only [div_mul_eq_mul_div,integral_div,← sub_div,abs_div,abs_of_pos hN] at he
  exact ((div_le_iff₀ hN).mp he).trans_eq (by ring)
end Flows.Billiards3D.Front
