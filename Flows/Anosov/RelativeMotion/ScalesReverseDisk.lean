module

public import Flows.Anosov.RelativeMotion.ScalesReverseLift
public import Flows.Anosov.Passages.PassageDiskAt

/-! # Regularity of the reversed charts -/

@[expose] public section
open Set Metric Manifold Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Flow.Normal Passage Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b d : Chart M} {p : M} {η : ℝ}

/-- Smoothness.
Compose the original chart with the linear exchange. -/
theorem smooth_reverse (hb : Smooth b) : Smooth (reverseBox b) := by
  have hf : ContMDiff Iᶜ Iᶜ 3 reverseLabels := reverseLabels.contDiff.contMDiff
  have hg : ContMDiff Iᶜ Iᶜ 3 reverseLabels.symm := reverseLabels.symm.contDiff.contMDiff
  exact ⟨(hf.comp_contMDiffOn hb.1).mono inter_subset_left,
    hb.2.comp hg.contMDiffOn (fun _ h => h.2)⟩

/-- Alignment.
Exchange the stable and unstable axes. -/
theorem aligned_reverse (hb : Smooth b) (ha : Aligned A b A.stable A.unstable p) :
    Aligned A.backward (reverseBox b) A.backward.stable A.backward.unstable p := by
  have hd (v : TangentSpace I₃ p) :
      coords (reverseBox b) p v = reverseLabels (coords b p v) := by
    have hf : ContMDiff Iᶜ Iᶜ 3 reverseLabels := reverseLabels.contDiff.contMDiff
    have hh := (hb.1.contMDiffAt (b.open_source.mem_nhds ha.1)).mdifferentiableAt (by decide)
    have hm := mfderiv_comp_apply p (hf.mdifferentiable (by decide) (b p)) hh v
    rw [mfderiv_eq_fderiv,reverseLabels.hasFDerivAt.fderiv] at hm
    exact hm
  have hX : coords (reverseBox b) p (A.backward.X p) =
      (-(coords b p (A.X p)).1.swap,(coords b p (A.X p)).2) := by
    rw [hd,show A.backward.X p = -A.X p from rfl,map_neg]
    change (-(coords b p (A.X p)).1.swap,-(-(coords b p (A.X p)).2)) = _
    rw [neg_neg]
  have h (v : TangentSpace I₃ p) :
      plane A.backward (reverseBox b) p v = (plane A b p v).swap := by
    rw [plane_apply,plane_apply,hX,hd]
    change (coords b p v).1.swap - (-(coords b p v).2 / (coords b p (A.X p)).2) •
      (-(coords b p (A.X p)).1.swap) = _
    rw [neg_div,neg_smul,smul_neg,neg_neg]
    rfl
  refine ⟨⟨ha.1,mem_univ _⟩,by rw [hX]; exact ha.2.1,?_,?_⟩
  · intro v hv he
    rw [h]
    exact ha.2.2.2 v hv he
  intro v hv he
  rw [h]
  exact ha.2.2.1 v hv he

/-- Reversed chart regularity.
Transport the local derivative estimates with the same exponent. -/
theorem disk_reverse (hd : DiskAt A η d p) (he : 0 ≤ η) (he' : η ≤ 1) :
    DiskAt A.backward η (reverseBox d) p := by
  obtain ⟨b,t,J,hb,ha,hf,hJ,hg⟩ := hd
  let L : Coordinates → Coordinates := reverseLabels
  let R : Coordinates → Coordinates := reverseLabels.symm
  have hRL : R (L (b p)) = b p := reverseLabels.symm_apply_apply _
  have h₁ (z) : HolderDerivative η L z :=
    HolderDerivative.of_two he he' reverseLabels.contDiff.contDiffAt
  have h₂ (z) : HolderDerivative η R z :=
    HolderDerivative.of_two he he' reverseLabels.symm.contDiff.contDiffAt
  have h₃ (z) : HolderSecond η L z :=
    HolderSecond.of_three reverseLabels.contDiff.contDiffAt he he'
  have h₄ (z) : HolderSecond η R z :=
    HolderSecond.of_three reverseLabels.symm.contDiff.contDiffAt he he'
  refine ⟨reverseBox b,-t,L ∘ J ∘ R,smooth_reverse hb,
    ha.mono (fun _ hu => aligned_reverse hb hu),?_,?_,?_⟩
  · have hh := (show HolderDerivative η (d ∘ b.symm) (R (L (b p))) from hRL.symm ▸ hf)
    exact (h₁ _).comp (hh.comp (h₂ _) he) he
  · have hh := (show HolderSecond η J (R (L (b p))) from hRL.symm ▸ hJ)
    exact (h₃ _).comp (hh.comp (h₄ _) he he') he he'
  filter_upwards [hg] with q hq
  change -(d q).2 = -(J (R (L (b q)))).2 ∧ (-(d q).2 = 0 → -(b q).2 = -t)
  rw [show R (L (b q)) = b q from reverseLabels.symm_apply_apply _]
  exact ⟨congrArg Neg.neg hq.1,fun h => congrArg Neg.neg (hq.2 (neg_eq_zero.mp h))⟩

end Flows.Anosov.Scales
