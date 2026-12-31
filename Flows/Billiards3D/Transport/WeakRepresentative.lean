import Flows.Billiards3D.Transport.WeakSigned
import Flows.Billiards3D.Transport.TransportReady

/-! # Bounded representatives of the signed correction -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard
local notation "Label" => E2 × ℝ
variable {D : Disk} {k : ℕ} {p : Label}

/-- Both terms vanish at a zero of the next weight. -/
theorem zero_flux (hw : D.weight (k+1) p = 0) : D.Y k p = 0 ∧ D.Z k p = 0 := by
  rw [Y,Z]
  simp only [hw,zero_smul,ite_self,true_and]
  rw [next_weight] at hw
  rcases mul_eq_zero.mp hw with h|h
  · simp [h]
  have hd : fderiv ℝ (globalCut D.T D.P (width D.δ D.e D.θ k)) (D.pos k p) = 0 :=
    IsLocalMin.fderiv_eq_zero (.of_forall fun y => h.trans_le (globalCut_range _ _ _ y).1)
  simp [cutJet,verticalTest,cutAngle,hd]

/-- Pointwise support and bound.
The representative agrees with the correction almost everywhere on the
intermediate tilts and vanishes on both endpoint copies. -/
theorem correction_rep {M : ℕ → ℝ} (hs : tsupport D.m ⊆ ball D.z D.δ)
    (hY : ∀ n, Measurable (D.Y n)) (hZ : ∀ n, Measurable (D.Z n))
    (hl : ∀ n, ∀ t ∈ Ioo (0:ℝ) 1, LocallyLipschitz (fun u => D.Y n (u,t)))
    (hd : 0 < D.δ) (hm : ∀ n, 0 ≤ M n)
    (he : ∀ n, ∀ᵐ p ∂interiorLabels D.z D.δ, |D.Z n p - planeDiv (D.Y n) p| ≤ M n) :
    ∃ b : ℕ → Label → ℝ, Active (χ D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ) b D.m ∧
      (∀ n, Measurable (b n)) ∧ (∀ n p, |b n p| ≤ M n) ∧
      ∀ n, ∀ᵐ p ∂interiorLabels D.z D.δ, b n p = D.Z n p - planeDiv (D.Y n) p := by
  let f n p := D.Z n p - planeDiv (D.Y n) p
  let S n := {p | (D.Y n p ≠ 0 ∨ D.Z n p ≠ 0) ∧ |f n p| ≤ M n}
  refine ⟨fun n => (S n).indicator (f n),?_,?_,?_,?_⟩
  · intro n p hp
    have hx : p ∈ S n := by_contra fun h => hp (indicator_of_notMem h _)
    have ht : p.2 ∈ Ioo (0:ℝ) 1 := by
      by_contra hn
      simpa [Y,Z,hn] using hx.1
    have hw : D.weight (n+1) p ≠ 0 := by
      intro hz
      obtain ⟨hy,hz'⟩ := zero_flux hz
      simpa [hy,hz'] using hx.1
    have hu : p.1 ∈ tsupport D.m := subset_closure (show p.1 ∈ Function.support D.m from
      right_ne_zero_of_mul (left_ne_zero_of_mul hw))
    refine ⟨ht,hu,fun i hi => ?_⟩
    rw [cut_label (hs hu) ht]
    exact weight_prefix hw i (Nat.lt_succ_of_le hi)
  · intro n
    have hf : Measurable (f n) := (hZ n).sub (measurable_planeDiv (hY n))
    exact hf.indicator (((measurableSet_eq_fun (hY n) measurable_const).compl.union
      (measurableSet_eq_fun (hZ n) measurable_const).compl).inter
      (measurableSet_le hf.abs measurable_const))
  · intro n p
    dsimp only
    by_cases hx : p ∈ S n
    · rw [indicator_of_mem hx]
      exact hx.2
    rw [indicator_of_notMem hx,abs_zero]
    exact hm n
  intro n
  filter_upwards [he n,label_zero_ae hd (hY n) (hl n)] with p hp hz
  by_cases hx : D.Y n p ≠ 0 ∨ D.Z n p ≠ 0
  · exact indicator_of_mem (show p ∈ S n from ⟨hx,hp⟩) _
  push Not at hx
  rw [indicator_of_notMem (show p ∉ S n from fun h => h.1.elim
    (fun h => h hx.1) (fun h => h hx.2)),hz hx.1,hx.2,sub_zero]

end Flows.Billiards3D.Front.Rotation.Transport.Disk
