import Flows.Billiards3D.Transport.WeakCut

/-! # Uniform differentiation of one cutoff in plane coordinates -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard Billiard3D.Table
local notation "X" => E3 × E3

/-- One cutoff after a change of coordinates.
Only the germ of the velocity must take values on the unit sphere. -/
theorem cut_derivative {T : Table} {P : Params} (ha : T.Adm P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : ℝ} {f : E2 → X} {x : E2},
      σ ∈ Ioc (0:ℝ) (1/2) → DifferentiableAt ℝ f x →
      (∀ᶠ u in 𝓝 x, ‖(f u).2‖ = 1) →
      DifferentiableAt ℝ (globalCut T P σ ∘ f) x ∧
      ‖fderiv ℝ (globalCut T P σ ∘ f) x‖ ≤ C * ‖fderiv ℝ f x‖ / σ := by
  obtain ⟨C,hc,h⟩ := global_deriv ha (le_refl (0:ℝ))
  refine ⟨C,hc,?_⟩
  intro σ f x hs hf hu
  have hh := (global_smooth ha (x := f x) hu.self_of_nhds hs).differentiableAt (by simp)
  refine ⟨hh.comp x hf,ContinuousLinearMap.opNorm_le_bound _ (div_nonneg
    (mul_nonneg hc (norm_nonneg _)) hs.1.le) ?_⟩
  intro v
  let a := fun t : ℝ => x + t • v
  have ea : a 0 = x := by simp [a]
  have da : HasDerivAt a v 0 := by
    simpa [a] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  let q := fun t => (f (a t)).1
  let p := fun t => if ‖(f (a t)).2‖ = 1 then (f (a t)).2 else (f x).2
  have hp (t) : ‖p t‖ = 1 := by
    unfold p
    split
    · assumption
    exact hu.self_of_nhds
  have hu' : ∀ᶠ t in 𝓝 (0:ℝ), ‖(f (a t)).2‖ = 1 :=
    da.continuousAt.eventually (by rw [ea]; exact hu)
  have eq : p =ᶠ[𝓝 (0:ℝ)] fun t => (f (a t)).2 := hu'.mono fun t ht => ite_eq_left ht
  have hf' := hf.hasFDerivAt
  have df : HasFDerivAt f (fderiv ℝ f x) (a 0) := by rw [ea]; exact hf'
  let w := fderiv ℝ f x v
  have dq : HasDerivAt q w.1 0 := df.fst.comp_hasDerivAt 0 da
  have dp : HasDerivAt p w.2 0 := (df.snd.comp_hasDerivAt 0 da).congr_of_eventuallyEq eq
  have hb := (h hs hp dq dp (hasDerivAt_const (0:ℝ) (0:ℝ))
    (norm_fst_le w) (norm_snd_le w) (by simp [div_nonneg (norm_nonneg w) hs.1.le]) (by simp)).2
  have hd : HasFDerivAt (globalCut T P σ ∘ f) (fderiv ℝ (globalCut T P σ ∘ f) x) (a 0) :=
    ea.symm ▸ (hh.comp x hf).hasFDerivAt
  have he := (hd.comp_hasDerivAt 0 da).congr_of_eventuallyEq
    (show (fun t => globalCut T P σ (flow0 0 (q t,p t))) =ᶠ[𝓝 (0:ℝ)]
      (globalCut T P σ ∘ f) ∘ a from by
        filter_upwards [eq] with t ht
        simp [flow0,ht,q])
  rw [he.deriv] at hb
  rw [Real.norm_eq_abs,div_mul_eq_mul_div,mul_assoc]
  exact hb.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((fderiv ℝ f x).le_opNorm v) hc) hs.1.le)

end Flows.Billiards3D.Front.Rotation.Transport.Disk
