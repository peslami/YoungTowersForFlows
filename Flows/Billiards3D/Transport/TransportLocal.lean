import Flows.Billiards3D.Transport.TransportSlice

/-! # One retained flight as a single integral -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard Motion
local notation "Label" => E2 × ℝ
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a : E2} {δ d L C e t θ M : ℝ} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}
    {hT : T.FiniteHorizon} {G : Phase T → ℝ}

/-- Integrability and exact localization on the section clock. -/
theorem local_reading (ha : T.Adm P) (hδ : 0 < δ) (hd : δ ≤ d)
    (hs : Regular (ball z d) τ g L) (hr : Rays T P F τ g z a δ)
    (hg : FlowTest (flow hT) M G) (t e θ : ℝ) (n : ℕ) {w : Label → ℝ → ℝ}
    (hi : Integrable (Function.uncurry w) ((diskLabels z δ).prod volume)) :
    let μ := diskLabels z δ
    let χ := Guard.χ T P F τ g z a δ e θ
    let f := observation hT P F τ g z a δ G t
    let j := Function.uncurry (liftLabel T P F τ g z a δ n)
    let φ := Function.uncurry (EndLocal.test hT P (decide (n=0)) t (width δ e θ n) G)
    Integrable (fun x => Function.uncurry w x * φ (j x)) (μ.prod volume) ∧
      localTerm μ (χ n) w (f n) (f (n+1)) =
        ∫ x, Function.uncurry w x * φ (j x) ∂μ.prod volume := by
  intro μ χ f j φ
  have : IsFiniteMeasure μ := label_finite z hδ
  have hm : Measurable (χ n) := (globalCut_meas _ _ _).comp (point_meas hd hs n)
  have hw := tested (g := fun p _ => χ n p) hi (hm.comp measurable_fst)
    (fun p _ => by
      have h : χ n p ∈ Icc (0:ℝ) 1 := globalCut_range _ _ _ _
      rw [abs_of_nonneg h.1]
      exact h.2)
  have hf (i : ℕ) := tested (f := fun p s => w p s*χ n p) (g := f i) hw
    (observation_meas hd hs hg i) (observation_bound hg i)
  have he (p : Label) (s : ℝ) :
      χ n p*w p s*(f n p s-f (n+1) p s) = w p s*φ (j (p,s)) :=
    local_observation ha hδ hr hT G t e θ n p s _
  have hu : Integrable (fun x => Function.uncurry w x * φ (j x)) (μ.prod volume) := by
    apply ((hf n).sub (hf (n+1))).congr
    filter_upwards with x
    rw [Function.uncurry_apply_pair,← he]
    simp only [Pi.sub_apply]
    ring
  refine ⟨hu,?_⟩
  rw [integral_prod _ hu,localTerm]
  simp_rw [he]
  rfl

end Flows.Billiards3D.Front.Rotation.Transport
