import Flows.Billiards3D.Landing.FrontUnit
import Flows.Billiards3D.Mixing.SinglePlaque
import Flows.Framework.Mixing.TheoremA

/-! # Uniform flow tests from approximate landing -/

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

/-- Uniform approximate landing of single fronts.
The constants precede all fronts and weights. -/
def FrontLanding (S : YoungStructure (flow h) X Y ι) (P : Params) (K C A a b ξ : ℝ) :=
  ∀ ℓ : StdPair, Starts T P ℓ → Lip K ℓ →
    ∀ f : E3 × E3 → ℝ, HolderControl (fun x : ℓ.leaf => f x) P.γ 1 →
      ∀ σ : SignedMeasure (Phase T), RepresentsFront h ℓ f σ →
        LandsWith.{0} S σ C A a b ξ 2

/-- Uniform estimate for flow tests.
The same rate holds for every initial weight and every front.
The variation bound pays for all initial times. -/
theorem FrontLanding.tests (hl : FrontLanding S P K C A a b ξ)
    {M d : ℝ} (hp : LipschitzPlaqueRate S (vol h) ξ 2 M d)
    (hd : 0 < d) (hb : 0 < b) (hC : 0 < C) (hA : 0 < A) (ha : 0 < a) :
    ∃ B c : ℝ, 1 ≤ B ∧ 0 < c ∧ FrontTests h P K B c := by
  let q := min b d
  let s := min (LandingScale.slope C A q * a) (q/2)
  have hq : 0 < q := lt_min hb hd
  have hs : 0 < s := lt_min
    (mul_pos (LandingScale.admissible hC hA hq).1 ha) (half_pos hq)
  let B := max (2*C + max M (2*(1+2*2)) * C^2) (2*1*exp (s*(2*C)))
  refine ⟨max 1 B,s,le_max_left _ _,hs,front_tests_of_unit ?_⟩
  intro ℓ hℓ hk f hf t ht
  obtain ⟨σ,hr,hv⟩ := hℓ.normalized h hf
  have hw := (hl ℓ hℓ hk f hf σ hr).uniform hp.flow (vol_unit h) hd
  apply hr.tests hℓ
  intro L g hg
  have hL := hg.constant
  apply (hw.2.2 L g hg t ht).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((max_le_max le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by norm_num)) (exp_pos _).le)).trans
      (le_max_right 1 B)) (by positivity)) (exp_pos _).le
end Flows.Billiards3D.Front
