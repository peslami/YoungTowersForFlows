import Flows.Billiards3D.Transport.TransportLocal
import Flows.Billiards3D.Rotation.SmoothTerminal
import Flows.Billiards3D.Rotation.RotationOrbitCompactSlice

/-! # The two disk readings from the retained terms -/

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

/-- Summation up to the terminal flight. -/
theorem disk_comparison (ha : T.Adm P) (hd : δ ∈ Ioc (0:ℝ) 1) (hu : δ ≤ d)
    (hs : Regular (ball z d) τ g L) (hr : Rays T P F τ g z a δ)
    (h : Kernels z δ e C m ψ κ) (hc : 0 ≤ C) (hv : ‖a‖ ≤ e) (he : e ∈ Ioc (0:ℝ) δ)
    (hk : ContDiff ℝ 1 κ) (hg : FlowTest (flow hT) M G)
    (hq : q ∈ Ioo (0:ℝ) 1) (ht : θ ∈ Ioo (0:ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    {b : ℕ → Label → ℝ} (hb : ∀ n, Measurable (b n))
    (hw : ∀ n p, |b n p| ≤ B*Real.sqrt (e/δ)*q^n)
    (hf : ∀ n, let v := Guard.χ T P F τ g z a δ e θ n
      Measurable v ∧ (∀ p, v p ∈ Icc (0:ℝ) 1) ∧
        (diskLabels z δ).real {p | v p ≠ 1} ≤ A*Real.sqrt (e/δ)*θ^n)
    (hx : Active (Guard.χ T P F τ g z a δ e θ) b m)
    (hstep : ∀ n, let f := observation hT P F τ g z a δ G t
      let v := Guard.χ T P F τ g z a δ e θ
      |localTerm (diskLabels z δ) (v n) (iterate v b δ z a m κ n) (f n) (f (n+1))| ≤
        D*M*Real.sqrt (e/δ)*q^n) :
    |diskRead hT F τ g z m κ G t a - diskRead hT F τ g z m κ G t 0| ≤
      comparisonCost C A B D q θ * M * Real.sqrt (e/δ) := by
  have H := comparison h hd hc hv he hk ⟨hq.1.le,hq.2⟩ ⟨ht.1.le,ht.2⟩ hA hB
    (fun n => (hf n).1) (fun n => (hf n).2.1) (fun n => (hf n).2.2) hb hw
    (observation hT P F τ g z a δ G t) (observation_meas hu hs hg)
    (observation_bound hg) hD hg.constant hstep (terminal h hd.1 hr hx hT G t)
  rw [slice_disk ha hu hs hr h hg ⟨zero_le_one,le_rfl⟩,
      slice_disk ha hu hs hr h hg ⟨le_rfl,zero_le_one⟩,one_smul,zero_smul] at H
  exact H

end Flows.Billiards3D.Front.Rotation.Transport
