import Flows.Billiards3D.Transport.EndLocalLipStep

/-! # Measurability of the weighted angular terms -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard Angular Smoothing
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {D : Disk} {k : ℕ} {p : Label} {s ε : ℝ} {H G : J → ℝ}
open History
variable {U : Bounds}

/-- Extension by zero at both end tilts. -/
theorem measurable_tilts {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {f : Label → E} (h : ∀ p : Label, p.2 ∈ Ioo (0:ℝ) 1 → LocalLip f p)
    (hz : ∀ p : Label, p.2 ∉ Ioo (0:ℝ) 1 → f p = 0) :
    Measurable f := by
  let S := {p : Label | p.2 ∈ Ioo (0:ℝ) 1}
  have hs : MeasurableSet S := measurable_snd measurableSet_Ioo
  apply measurable_of_restrict_of_restrict_compl hs
  · apply Continuous.measurable
    apply continuousOn_iff_continuous_domRestrict.mp
    intro p hp
    obtain ⟨s,hs,C,hC⟩ := h p hp
    exact ((hC.continuousOn p (mem_of_mem_nhds hs)).continuousAt hs).continuousWithinAt
  · have he : Sᶜ.domRestrict f = fun _ => 0 := funext fun p => hz p p.property
    rw [he]
    exact measurable_const

/-- Scalar weight in an angular derivative. -/
theorem scale_jet (T : Table) (P : Params) (initial : Bool) (σ : ℝ)
    (x : X) (w : E3) (r : ℝ) :
    cutJet T P initial σ x (r • w) = r * cutJet T P initial σ x w := by
  unfold cutJet
  split
  · unfold verticalTest
    rw [show ((0:E3),r • w) = r • ((0:E3),w) by simp,map_smul,smul_eq_mul]
  unfold cutAngle
  have hh : advance P.sf (T.nrm (previous P x).1) x (r • w) =
      r * advance P.sf (T.nrm (previous P x).1) x w := by
    unfold advance
    rw [real_inner_smul_left]
    ring
  rw [hh,show ∀ t : ℝ, ((r*t) • x.2,r • w) = r • (t • x.2,w) by simp [mul_smul],
    map_smul,smul_eq_mul]

/-- The cutoff derivative as a measurable function of state and vector. -/
theorem measurable_jet (T : Table) (P : Params) (initial : Bool) (σ : ℝ)
    {x : Label → X} {w : Label → E3} (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun p => cutJet T P initial σ (x p) (w p)) := by
  have hf : Measurable (fun p => fderiv ℝ (globalCut T P σ) (x p)) := by fun_prop

  have hap : Continuous (fun u : (X →L[ℝ] ℝ) × X => u.1 u.2) :=
    continuous_fst.clm_apply continuous_snd
  cases initial
  · have hn : Measurable (fun p => T.nrm (previous P (x p)).1) :=
      measurable_nrm.comp (hx.fst.sub ((measurable_const (a := P.sf)).smul hx.snd))
    have he : Measurable (fun p => advance P.sf (T.nrm (previous P (x p)).1) (x p) (w p)) :=
      (measurable_const.mul (hw.inner hn)).mul (hx.snd.inner hn).inv
    exact hap.measurable.comp (hf.prodMk ((he.smul hx.snd).prodMk hw))
  exact hap.measurable.comp (hf.prodMk ((measurable_const (a := (0:E3))).prodMk hw))

end Flows.Billiards3D.Front.Rotation.Transport.Disk
