import Flows.Billiards3D.Transport.TransportObservation

/-! # Terminal time and the local observation -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard Motion
local notation "Label" => E2 × ℝ
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a : E2} {δ d L C e t θ M : ℝ} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}
    {hT : T.FiniteHorizon} {G : Phase T → ℝ}

/-- Admissible rays throughout the tilt interval. -/
def Rays (T : Table) (P : Params) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z a : E2) (δ : ℝ) : Prop :=
  ∀ u ∈ ball z δ, ∀ l ∈ Icc (0:ℝ) 1, ‖velocity F g (l • a) u‖ = 1 ∧
    Clear T P (front F τ g z (l • a) u,velocity F g (l • a) u) ∧
    |time τ z (l • a) u| ≤ P.sf

/-- Vanishing of the remaining reading. -/
theorem terminal {χ b : ℕ → Label → ℝ} (h : Kernels z δ e C m ψ κ)
    (hd : 0 < δ) (hr : Rays T P F τ g z a δ) (hb : Active χ b m)
    (hT : T.FiniteHorizon) (G : Phase T → ℝ) (t : ℝ) :
    ∃ n, read (diskLabels z δ) (iterate χ b δ z a m κ n)
      (observation hT P F τ g z a δ G t n) = 0 := by
  obtain ⟨n,_,hn⟩ := terminal_index T P t δ
  refine ⟨n,?_⟩
  unfold read
  rw [← integral_zero _ ℝ (μ := diskLabels z δ)]
  apply integral_congr_ae
  filter_upwards with p
  rw [← integral_zero _ ℝ (μ := (volume : Measure ℝ))]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hx : iterate χ b δ z a m κ n p s = 0
  · rw [hx,zero_mul]
  have hs := (iterate_support hb δ z a κ n p s hx).2.1
  have hb' : |s| ≤ δ := closure_minimal (show Function.support κ ⊆ {x | |x| ≤ δ}
    from fun x hx => h.interval x hx) (isClosed_le continuous_abs continuous_const) hs
  have hp := diskCoord_mem z hd p
  have ht := (hr _ hp.1 _ hp.2).2.2
  have hz := (hn (F := F) (g := g) ht hb' n le_rfl).1
  simp only [observation,liftLabel,hz,zero_mul,mul_zero]

/-- Difference of readings on one physical flight. -/
theorem local_observation (ha : T.Adm P) (hd : 0 < δ) (hr : Rays T P F τ g z a δ)
    (hT : T.FiniteHorizon) (G : Phase T → ℝ) (t e θ : ℝ)
    (n : ℕ) (p : Label) (s : ℝ) (w : ℝ) :
    Guard.χ T P F τ g z a δ e θ n p*w*
      (observation hT P F τ g z a δ G t n p s -
       observation hT P F τ g z a δ G t (n+1) p s) =
    w * Function.uncurry (EndLocal.test hT P (decide (n=0)) t (width δ e θ n) G)
      (liftLabel T P F τ g z a δ n p s) := by
  have hp := diskCoord_mem z hd p
  obtain ⟨hv,hc,ht⟩ := hr _ hp.1 _ hp.2
  simp only [Guard.χ,Function.comp_apply,Function.uncurry_apply_pair,observation,
    EndLocal.test,liftLabel,Guard.point,delta_gate,same_orbit ha hv hc ht hT]
  ring

end Flows.Billiards3D.Front.Rotation.Transport
