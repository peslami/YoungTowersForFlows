import Flows.Billiards3D.Landing.FrontBoundary
import Flows.Billiards3D.Landing.FrontPull

/-! # Centered observations on timed descendants -/

open Billiard3D MeasureTheory Set Filter Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion
variable {T : Table} {ℓ : StdPair} {G : Coll} {s : G.ι → ℝ}

variable {P : Params} {h : T.FiniteHorizon} {n : ℕ} {K t L : ℝ}
    {f : E3 × E3 → ℝ} {g : Phase T → ℝ}

/-- Centered sum.
Each summand uses the time left after the actual cut of that front. -/
theorem Spread.center (hw : Spread T ℓ G s) (ha : T.Adm P) (hs : Starts T P ℓ)
    (hp : ∀ i, T.IsPair P (G.pair i))
    (hm : ∀ i, Move T P ℓ (G.pair i) n (s i) K)
    (hf : HolderControl (fun x : ℓ.leaf => f x) P.γ 1)
    (hg : FlowTest (flow h) L g) (t : ℝ) :
    HasSum (fun i => G.p i *
      ((∫ x, f (act T (-s i) x) * g (observeAt h (t-s i) x) ∂(G.pair i).meas) -
        (∫ x, f (act T (-s i) x) ∂(G.pair i).meas)*(∫ p, g p ∂vol h)))
      ((∫ x, f x * g (observeAt h t x) ∂ℓ.meas) -
        (∫ x, f x ∂ℓ.meas)*(∫ p, g p ∂vol h)) := by
  obtain ⟨h₁,hmf,hb⟩ := hs.weight hf
  let _ : IsFiniteMeasure ℓ.meas := ⟨h₁.trans_lt ENNReal.one_lt_top⟩
  have hi : Integrable f ℓ.meas :=
    (integrable_const 1).mono' hmf (by simpa only [Real.norm_eq_abs] using hb)
  have hj : Integrable (fun x => f x * g (observeAt h t x)) ℓ.meas :=
    hi.mul_bdd (hg.measurable.comp (((flow h).time t).comp (project_meas h))).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg.bound _)
  refine ((hw.integral hj).sub ((hw.integral hi).mul_right (∫ p, g p ∂vol h))).congr_fun ?_
  intro i
  rw [mul_sub,← mul_assoc]
  congr 2
  apply integral_congr_ae
  filter_upwards [(hp i).std.isGen.toIsGenStdPair.ae_leaf] with x hx
  rw [(hm i).pull_observe ha hs h t hx]

end Flows.Billiards3D.Front
