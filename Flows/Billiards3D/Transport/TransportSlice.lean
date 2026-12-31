import Flows.Billiards3D.Transport.TransportDuration

/-! # Recovery of the disk observations -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard Motion
local notation "Label" => E2 × ℝ
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a : E2} {δ d L C e t θ M : ℝ} {m ψ : E2 → ℝ} {κ : ℝ → ℝ}
    {hT : T.FiniteHorizon} {G : Phase T → ℝ}

/-- Interchange of the initial plane and time integrals. -/
theorem slice_swap {f : Label → ℝ → ℝ} (hm : UnitWeight m) (hk : UnitWeight κ)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ p s, |f p s| ≤ 1) (l : ℝ) :
    sliceRead m κ f l = ∫ s, κ s * ∫ u, m u * f (u,l) s := by
  have hi : Integrable m := .of_integral_ne_zero (by rw [hm.total]; norm_num)
  have hj : Integrable κ := .of_integral_ne_zero (by rw [hk.total]; norm_num)
  have hu := tested (f := fun u s => m u*κ s) (g := fun u s => f (u,l) s)
    (hi.mul_prod hj) (hf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    (fun _ _ => hb _ _)
  rw [sliceRead]
  simp_rw [← integral_const_mul]
  simp_rw [← mul_assoc, mul_comm (κ _) (m _)]
  exact integral_integral_swap (f := fun u s => m u*κ s*f (u,l) s) hu

/-- Reading a fixed tilt in physical phase space. -/
theorem slice_disk (ha : T.Adm P) (hd : δ ≤ d) (hs : Regular (ball z d) τ g L)
    (hr : Rays T P F τ g z a δ) (h : Kernels z δ e C m ψ κ)
    (hg : FlowTest (flow hT) M G) {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) :
    sliceRead m κ (observation hT P F τ g z a δ G t 0) l =
      diskRead hT F τ g z m κ G t (l • a) := by
  rw [slice_swap h.plane h.clock (observation_meas hd hs hg 0)
    (observation_bound hg 0),diskRead]
  apply integral_congr_ae
  filter_upwards with s
  apply congrArg (fun x => κ s*x)
  apply integral_congr_ae
  filter_upwards with u
  by_cases hm : m u = 0
  · simp [hm]
  have hu := h.disk u hm
  obtain ⟨hp,hc,ht⟩ := hr u hu l hl
  have he : diskCoord z δ (u,l) = (u,l) :=
    ite_eq_left (show (u,l) ∈ ball z δ ×ˢ Icc (0:ℝ) 1 from ⟨hu,hl⟩)
  simp only [observation,liftLabel,Guard.point,he,arrivalGate,↓reduceIte,one_mul,
    same_orbit ha hp hc ht hT]

end Flows.Billiards3D.Front.Rotation.Transport
