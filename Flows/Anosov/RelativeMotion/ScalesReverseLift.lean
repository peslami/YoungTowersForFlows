module

public import Flows.Anosov.RelativeMotion.ScalesExchange
public import Flows.Anosov.Sections.SectionReverseBox

/-! # Reversing strong lifts -/

@[expose] public section
open Set Metric Manifold Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b d : Chart M} {p : M} {η : ℝ}
variable {u v : ℝ × ℝ} {t s : ℝ}

/-- Integrand.
Reverse the sign along the exchanged segment. -/
theorem along_reverse (hb : A.Adapted b) (h : A.Inside b u.swap v.swap t)
    (hs : s ∈ Icc (0:ℝ) 1) :
    A.backward.along (reverseBox b) u v s = -A.along b u.swap v.swap s :=
  swapped_pull hb (reverse_disk b) (side u v s) (v-u) (hb.base (h.stays _ hs))

/-- Height.
Integrate the sign change. -/
theorem height_reverse (hb : A.Adapted b) (h : A.Inside b u.swap v.swap t)
    (hs : s ∈ Icc (0:ℝ) 1) :
    A.backward.height (reverseBox b) u v (-t) s = -A.height b u.swap v.swap t s := by
  unfold height
  have he : (∫ a in (0:ℝ)..s, A.backward.along (reverseBox b) u v a) =
      ∫ a in (0:ℝ)..s, -A.along b u.swap v.swap a := by
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le hs.1] at ha
    exact along_reverse hb h ⟨ha.1,ha.2.trans hs.2⟩
  rw [he, intervalIntegral.integral_neg]
  ring

/-- Admissibility.
Keep the lifted segment inside the exchanged target. -/
theorem inside_reverse (hb : A.Adapted b) (h : A.Inside b u.swap v.swap t) :
    A.backward.Inside (reverseBox b) u v (-t) := by
  refine ⟨h.cont.neg.congr (fun _ hs => along_reverse hb h hs),?_⟩
  intro s hs
  refine ⟨mem_univ _,?_⟩
  change ((side u v s).swap,-A.backward.height (reverseBox b) u v (-t) s) ∈ b.target
  rw [height_reverse hb h hs,neg_neg]
  exact h.stays _ hs

/-- Short lift.
Preserve the uniform tangent bound under reversal. -/
theorem short_reverse (hb : A.Adapted b) (h : Plante.ShortLift A b u.swap v.swap t) :
    Plante.ShortLift A.backward (reverseBox b) u v (-t) := by
  refine ⟨inside_reverse hb h.toInside,?_⟩
  intro s hs w
  let z : Coordinates := (v-u,-A.backward.along (reverseBox b) u v s)
  have hw : reverseLabels.symm w =
      (side u.swap v.swap s,A.height b u.swap v.swap t s) := by
    change ((side u v s).swap,-A.backward.height (reverseBox b) u v (-t) s) = _
    rw [height_reverse hb h.toInside hs,neg_neg]
    rfl
  have hz : reverseLabels.symm z = (v.swap-u.swap,-A.along b u.swap v.swap s) := by
    change ((v-u).swap,-(-A.backward.along (reverseBox b) u v s)) = _
    rw [neg_neg,along_reverse hb h.toInside hs]
    rfl
  have ht : reverseLabels.symm w ∈ b.target := hw.symm ▸ h.stays _ hs
  have hg : ContMDiff Iᶜ Iᶜ 1 reverseLabels.symm := reverseLabels.symm.contDiff.contMDiff
  have hd := mfderiv_comp_apply w (hb.back ht) (hg.mdifferentiable one_ne_zero w) z
  rw [mfderiv_eq_fderiv,reverseLabels.symm.hasFDerivAt.fderiv] at hd
  change A.len (b.symm (reverseLabels.symm w))
    (mfderiv Iᶜ I₃ (b.symm ∘ reverseLabels.symm) w z) ≤ 1
  rw [hd]
  change A.len (b.symm (reverseLabels.symm w))
    (mfderiv Iᶜ I₃ b.symm (reverseLabels.symm w) (reverseLabels.symm z)) ≤ 1
  rw [hw,hz]
  exact h.bound s hs

end Flows.Anosov.Scales
