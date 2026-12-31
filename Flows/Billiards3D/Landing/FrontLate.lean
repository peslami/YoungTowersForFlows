import Flows.Billiards3D.Landing.FrontLanding

/-! # Uniform landing from delayed volume estimates -/

open Billiard3D MeasureTheory Set Filter Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion FlightLayer
variable {T : Table} {h : T.FiniteHorizon} {d g : Phase T → ℝ} {δ α L : ℝ}

variable {P : Params} {ℓ : StdPair} {f : E3 × E3 → ℝ} {K N A c t : ℝ}

variable {X Y ι : Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {S : YoungStructure (flow h) X Y ι}
    {C a b ξ : ℝ}

/-- Late observations on the original front.
The threshold is uniform over the initial measures and the tests. -/
def Late (h : T.FiniteHorizon) (P : Params) (K C : ℝ) :=
  ∀ ℓ : StdPair, Starts T P ℓ → Lip K ℓ →
    ∀ f : E3 × E3 → ℝ, HolderControl (fun x : ℓ.leaf => f x) P.γ 1 →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ L g, FlowTest (flow h) L g →
        ∀ t : ℝ, C*log (1/δ)+C ≤ t →
          |(∫ x, f x * g (observeAt h t x) ∂ℓ.meas) -
            (∫ x, f x ∂ℓ.meas)*(∫ p, g p ∂vol h)| ≤ C*L*(1+ℓ.bdry)*δ^P.γ

/-- Late observations after normalization. -/
theorem Late.signed (hw : Late h P K C) (hs : Starts T P ℓ) (hl : Lip K ℓ)
    (hf : HolderControl (fun x : ℓ.leaf => f x) P.γ 1)
    {σ : SignedMeasure (Phase T)} (hr : RepresentsFront h ℓ f σ)
    (hd : 0 < δ) (hu : δ ≤ 1) (hg : FlowTest (flow h) L g) (ht : C*log (1/δ)+C ≤ t) :
    |signedTest σ (g ∘ (flow h).act t) - σ univ * (∫ p, g p ∂vol h)| ≤ C*L*δ^P.γ := by
  have hR := hs.pre.std.toIsGenStdPair.bdry_nonneg
  have hm := hr (fun _ => 1) measurable_const (by simp)
  simp only [signedTest_one,mul_one] at hm
  have he := hr (g ∘ (flow h).act t) (hg.measurable.comp ((flow h).time t))
    (fun _ => hg.bound _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+ℓ.bdry)
  nth_rw 1 [← abs_of_nonneg (show 0 ≤ 1+ℓ.bdry by positivity)]
  rw [← abs_mul,mul_sub,he,← mul_assoc,hm]
  exact (hw ℓ hs hl f hf δ hd hu L g hg t ht).trans_eq (by ring)
end Flows.Billiards3D.Front
