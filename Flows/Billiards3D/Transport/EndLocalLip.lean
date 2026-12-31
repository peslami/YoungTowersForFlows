import Flows.Billiards3D.Transport.TransportBase
import Flows.Billiards3D.Transport.EndLocalAngularSupport

/-! # Local Lipschitz estimates in the open interval of tilts -/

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

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Local application of a linear map. -/
theorem lip_apply {f : Label → A →L[ℝ] B} {g : Label → A} (hf : LocalLip f p)
    (hg : LocalLip g p) : LocalLip (fun x => f x (g x)) p := by
  have hc : ContDiff ℝ 1 (fun y : (A →L[ℝ] B) × A => y.1 y.2) :=
    contDiff_fst.clm_apply contDiff_snd
  exact (hf.pair hg).post hc

/-- Local multiplication by a scalar. -/
theorem lip_smul {f : Label → ℝ} {g : Label → A} (hf : LocalLip f p)
    (hg : LocalLip g p) : LocalLip (fun x => f x • g x) p := by
  have hc : ContDiff ℝ 1 (fun y : ℝ × A => y.1 • y.2) :=
    contDiff_fst.smul contDiff_snd
  exact (hf.pair hg).post hc

end

/-- Vanishing outside the retained set.
The entire weight is zero before multiplying by any angular vector. -/
theorem weight_zero (h : D.Ready U) (hm : tsupport D.m ⊆ ball D.z D.δ)
    (hl : p.2 ∈ Ioo (0:ℝ) 1) (hc : p ∉ D.live k) : D.weight k p = 0 := by
  by_contra hn
  have hv : D.m p.1 ≠ 0 := by
    intro hz
    apply hn
    unfold weight
    rw [hz,mul_zero,zero_mul]
  exact hc ⟨hm (subset_closure hv),h.inside hl,weight_prefix hn⟩

/-- Local regularity of the first angular density. -/
theorem Ready.lip_initial (h : D.Ready U) (hm : ContDiff ℝ 1 D.m)
    (hs : tsupport D.m ⊆ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1) :
    LocalLip (D.v 0) p := by
  by_cases hu : p.1 ∈ ball D.z D.δ
  · have hv : ContDiffAt ℝ 1 (fun x : Label => slope D.g (x.2 • D.a) x.1) p :=
      ((h.regular.smooth _ hu).1.comp p contDiffAt_fst).add
        (contDiffAt_snd.smul contDiffAt_const)
    have h₁ := smooth_altitude (Rotation.inside (h.regular.small _ hu)
      ((h.inside hl).le.trans (h.aperture.2.trans h.radius.2)))
    have ht : ContDiffAt ℝ 1 (fun x : Label => vertical D.F D.g D.a x.2 x.1) p :=
      contDiffAt_const.add ((((h₁.fderiv_right (m := 1) (by simp)).comp p hv).clm_apply
        contDiffAt_const).smul contDiffAt_const)
    have hw : ContDiffAt ℝ 1 (fun x : Label => D.δ^2 * D.m x.1) p :=
      contDiffAt_const.mul (hm.contDiffAt.comp p contDiffAt_fst)
    refine (of_c1 (hw.smul ht)).congr ?_
    filter_upwards [continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hl)] with y hy
    simp [v,hy,angle,weight]
  refine (of_c1 (contDiffAt_const (c := (0:E3)))).congr ?_
  filter_upwards [continuousAt_fst.eventually (notMem_tsupport_iff_eventuallyEq.mp
    (mt (@hs p.1) hu))] with y hy
  simp [v,weight,show D.m y.1 = 0 from hy]

end Flows.Billiards3D.Front.Rotation.Transport.Disk
