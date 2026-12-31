import Flows.Billiards3D.Rotation.TiltComparison
import Flows.Billiards3D.Transport.TransportSigned
import Flows.Billiards3D.Rotation.RotationOrbitSupport
import Flows.Billiards3D.Transport.EndLocalInjective

/-! # From the signed representation to a disk comparison -/

open Billiard3D MeasureTheory Set Filter Metric Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Motion Guard Smoothing
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a : E2} {δ d L C e t θ M q A B D : ℝ} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}
    {hT : T.FiniteHorizon} {G : Phase T → ℝ}
variable {lam ε W : ℝ}

/-- Summed angular estimate on a disk.
The constants for the terminal observations and the two geometric series
are independent of the number of collisions. -/
theorem Signed.compare (hw : Signed T P F τ g z a δ e θ q lam A B m κ)
    (ha : T.Adm P) (hd : δ ∈ Ioc (0:ℝ) 1) (hu : δ ≤ d)
    (hs : Regular (ball z d) τ g L) (hv : ‖a‖ ≤ e) (he : e ∈ Ioc (0:ℝ) δ)
    (hε : 0 < ε) (ho : OrbitMargin T P F τ g z δ e ε)
    (h : Kernels z δ e C m ψ κ) (hc : 0 ≤ C) (hk : ContDiff ℝ 1 κ)
    (hg : FlowTest (flow hT) M G) (ht : P.sf+δ ≤ t)
    (hq : q ∈ Ioo (0:ℝ) 1) (hθ : θ ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ lam) (hle : lam ≤ θ*q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (h₀ : width δ e θ 0 ≤ P.κ^2) (h₁ : width δ e θ 0 ≤ 1/2)
    (hf : ∀ n, let v := Guard.χ T P F τ g z a δ e θ n
      Measurable v ∧ (∀ p, v p ∈ Icc (0:ℝ) 1) ∧
        (diskLabels z δ).real {p | v p ≠ 1} ≤ D*Real.sqrt (e/δ)*θ^n)
    (hx : ∀ {initial : Bool} {σ : ℝ} {K : Set J}, EndLocal.Slice T P initial t σ K →
      σ ∈ Ioc (0:ℝ) (1/2) →
      LocalBound K (Function.uncurry (EndLocal.test hT P initial t σ G)) (W*M/σ)) :
    |diskRead hT F τ g z m κ G t a - diskRead hT F τ g z m κ G t 0| ≤
      comparisonCost C D B (W*(Real.pi*A)) q θ * M * Real.sqrt (e/δ) := by
  obtain ⟨b,v,ha',hb,hb',hv',hv₀,hi⟩ := hw
  have hr := ho.rays hε hv
  refine disk_comparison ha hd hu hs hr h hc hv he hk hg hq hθ hD hB
    (by positivity) hb hb' hf ha' ?_
  intro n
  have hm := zero_le_one.trans hg.constant
  obtain ⟨K,hK,hS,hj⟩ := compact_orbit ha hd.1 he.1 hθ h₀ ht hε ho n
  have hy : width δ e θ n ∈ Ioc (0:ℝ) (1/2) :=
    ⟨width_pos hd.1 he.1 hθ.1 _,(width_le hd.1 he.1 hθ n).1.trans h₁⟩
  have hcost (k) := cost_integrable (z := z) h.clock hd.1 (hb k) (hb' k)
  have hw' := iterate_integrable h hd.1 hc hv (he.2.trans hd.2) hk
    (fun k => (hf k).1) (fun k => (hf k).2.1) hcost n
  obtain ⟨hp,hread⟩ := local_reading ha hd.1 hu hs hr hg t e θ n hw'
  refine (congrArg abs hread).trans_le ?_
  refine (terminal_bound hK (div_nonneg (mul_nonneg hW hm) hy.1.le)
    (hx hS hy) (hS.injective ha hy) hd.1 h.clock (hv₀ n)
    (.of_forall (angular_mem hj h hv (hv' n))) hw'
    (.of_forall (iterate_mem hj h hv ha')) hp ?_).trans
      (terminal_scale hd.1 he.1 hθ.1 hle hl hA hW hm n)
  intro H hH hc' hf'
  exact hi n H hH hc' (fun x hr' hδ =>
    hf' _ (hj a hv x.1 (fun _ => hr' _ (by omega)) x.2 hδ))

end Flows.Billiards3D.Front.Rotation.Transport
