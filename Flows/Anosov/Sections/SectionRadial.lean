module

public import Flows.Anosov.Sections.SectionWindowLength
public import Flows.Anosov.Sections.SectionForward

/-! # Height along radial segments -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}

/-- Height on a radial segment.
Rescaling the endpoint and rescaling the time of integration give
the same point of the strong lift. -/
theorem radial_height (A : Flow M) (b : Chart M) (v : ℝ × ℝ) (t : ℝ) :
    A.height b 0 v 0 t = A.advance b 0 (t • v) 0 := by
  have h (s : ℝ) : A.along b 0 (t • v) s = t * A.along b 0 v (t*s) := by
    simp only [along,side,smul_zero,zero_add,sub_zero,smul_smul,mul_comm s t,map_smul,smul_eq_mul]
  unfold advance height
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (A.along b 0 v) t
  rw [smul_eq_mul,mul_zero,mul_one] at he
  rw [he]

/-- Regular lift over the middle third.
The parameter endpoints are interior to the longer lift. The factor
in the speed bound is the same for either sign of the first label. -/
theorem radial_segment (hb : A.Adapted b) {x C : ℝ} (hx : x ≠ 0)
    (hi : A.Inside b 0 (x,0) 0)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, Relative.Compares A b C
      (b.symm (side 0 (x,0) t,A.height b 0 (x,0) 0 t))) :
    ∃ γ : ℝ → M, A.UnstableSegment γ (1/3) (2/3) ∧
      (∀ t, γ t = A.fromCenter b (t*x,0)) ∧
      |x| ≤ 3 * (C * A.arcCoord γ (1/3) (2/3)) := by
  let γ := fun t => b.symm (side 0 (x,0) t,A.height b 0 (x,0) 0 t)
  have hg : ContMDiffOn I₁ I₃ 1 γ (Icc 0 1) := by
    have ht : ContDiff ℝ 1 (side 0 (x,0)) := by unfold side; fun_prop
    exact hb.2.2.1.comp (ht.contDiffOn.prodMk hi.regular).contMDiffOn hi.stays
  have hm {t : ℝ} (ht : t ∈ Icc (1/3:ℝ) (2/3)) : t ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hv (t : ℝ) (ht : t ∈ Icc (1/3:ℝ) (2/3)) :
      mfderiv I₁ I₃ γ t 1 ∈ A.unstable (γ t) ∧
      (chartVector b (γ t) (mfderiv I₁ I₃ γ t 1)).1.1 = x := by
    have h := hm ht
    have hd := (hi.height_derivative (Ioo_subset_Icc_self h)).hasDerivAt
      (Icc_mem_nhds h.1 h.2)
    have hp := hi.stays t (Ioo_subset_Icc_self h)
    have he := congrArg Prod.fst (hb.velocity hd hp)
    rw [sub_zero] at he
    refine ⟨(hb.unstable (b.map_target hp)).mpr ⟨?_,?_⟩,congrArg Prod.fst he⟩
    · exact (hb.segment (γ := γ) hd hp EventuallyEq.rfl).trans (add_neg_cancel _)
    exact congrArg Prod.snd he
  have hγ : A.UnstableSegment γ (1/3) (2/3) := by
    refine ⟨by norm_num,fun t ht => hg.contMDiffAt (Icc_mem_nhds (hm ht).1 (hm ht).2),
      fun t ht => (hv t ht).1,?_⟩
    intro t ht
    apply A.len_pos
    intro he
    have hf := (hv t ht).2
    rw [he,chartVector,map_zero] at hf
    exact hx hf.symm
  refine ⟨γ,hγ,?_,?_⟩
  · intro t
    simp [γ,fromCenter,side,radial_height]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (A.arcCoord γ (1/3))
    (A.arcSpeed γ) hγ.lt hγ.coord_continuous (fun _ hz => hγ.coord_deriv hz)
  obtain ⟨hv',hw⟩ := hv t (Ioo_subset_Icc_self ht)
  have h : |(chartVector b (γ t) (mfderiv I₁ I₃ γ t 1)).1.1| ≤ C * A.arcSpeed γ t :=
    (hc t (Ioo_subset_Icc_self (hm (Ioo_subset_Icc_self ht))) _ hv').2
  rw [hw,he,show A.arcCoord γ (1/3) (1/3) = 0 by simp [arcCoord]] at h
  exact h.trans_eq (by ring)

end Flows.Anosov.Flow
