module

public import Flows.Anosov.RelativeMotion.RelativeSubarcs

/-! # Uniform terminal length of lifted subintervals -/

@[expose] public section
open Set Real Metric Manifold Bundle Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Flow.Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {x y u v h r C : ℝ} {I : Set ℝ} {n : ℕ}

/-- Length at terminal time.
Integrate the speed using the upper bound for unstable expansion. -/
theorem final_length (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ ball (0:ℝ) U.r)
    (hi : I ⊆ ball (0:ℝ) U.r) (ho : Convex ℝ I) (hu : u ∈ I) (hv : v ∈ I)
    (ha : A.Inside U.b (u,y) (v,y) (arcTime U x y u))
    (hc : ∀ z ∈ I, Compares A U.b C (arc U x y z))
    (hb : ∀ z ∈ I, A.un n (arc U x y z) * (C * |v-u|) ≤ r) :
    ∃ γ, Tangent A.unstable γ ∧ γ 0 = A.act n (arc U x y u) ∧
      γ 1 = A.act n (arc U x y v) ∧ length A γ ≤ ENNReal.ofReal r := by
  let T := A.height U.b (u,y) (v,y) (arcTime U x y u)
  let γ := fun a => U.b.symm (side (u,y) (v,y) a,T a)
  have hg : ContMDiffOn I₁ I₃ 1 γ (Icc 0 1) := by
    have ht : ContDiff ℝ 1 (side (u,y) (v,y)) := by unfold side; fun_prop
    exact U.adapted.2.2.1.comp (ht.contDiffOn.prodMk ha.regular).contMDiffOn ha.stays
  have hh (a : ℝ) (ha' : a ∈ Ioo (0:ℝ) 1) :
      mfderiv I₁ I₃ γ a 1 ∈ A.unstable (γ a) ∧
      (chartVector U.b (γ a) (mfderiv I₁ I₃ γ a 1)).1.1 = v-u := by
    have ht := (ha.height_derivative (Ioo_subset_Icc_self ha')).hasDerivAt
      (Icc_mem_nhds ha'.1 ha'.2)
    have hp := ha.stays a (Ioo_subset_Icc_self ha')
    have he := congrArg Prod.fst (U.adapted.velocity ht hp)
    refine ⟨(U.adapted.unstable (U.b.map_target hp)).mpr ⟨?_,?_⟩,congrArg Prod.fst he⟩
    · exact (U.adapted.segment (γ := γ) ht hp EventuallyEq.rfl).trans (add_neg_cancel _)
    exact (congrArg Prod.snd he).trans (sub_self y)
  have hd (a : ℝ) (ha' : a ∈ Ioo (0:ℝ) 1) :
      mfderiv I₁ I₃ (A.act n ∘ γ) a 1 = A.push n (γ a) (mfderiv I₁ I₃ γ a 1) :=
    mfderiv_comp_apply a ((A.spatial n).mdifferentiable (by decide) (γ a))
      ((hg.contMDiffAt (Icc_mem_nhds ha'.1 ha'.2)).mdifferentiableAt one_ne_zero) 1
  refine ⟨A.act n ∘ γ,⟨((A.spatial n).of_le (by decide : (1:WithTop ℕ∞) ≤ 3)).comp_contMDiffOn hg,
    ?_⟩,?_,?_,length_of_speed ?_⟩
  · intro a ha'
    rw [hd a ha']
    exact (A.invariant n _ _).2.mp (hh a ha').1
  · simp [γ,T,height,side,arc]
  · have he : γ 1 = arc U x y v := by
      simpa only [mul_one,sub_add_cancel] using
        (arc_side hx hy (hi hu) (hi hv) (right_mem_Icc.mpr zero_le_one))
    exact congrArg (A.act n) he
  intro a ha'
  have hm : (v-u)*a+u ∈ I := by
    rw [show (v-u)*a+u = (1-a) • u + a • v by simp only [smul_eq_mul]; ring]
    exact ho hu hv (sub_nonneg.mpr ha'.2.le) ha'.1.le (sub_add_cancel _ _)
  have he : γ a = arc U x y ((v-u)*a+u) := arc_side hx hy (hi hu) (hi hv) (Ioo_subset_Icc_self ha')
  have hc' : Compares A U.b C (γ a) := he.symm ▸ hc _ hm
  have hb' : A.un n (γ a) * (C * |v-u|) ≤ r := by rw [he]; exact hb _ hm
  obtain ⟨hw,hw'⟩ := hh a ha'
  rw [hd a ha',Function.comp_apply,A.factor_spec A.unstable_line n (γ a) _ hw]
  have h := (hc' _ hw).1
  rw [hw'] at h
  exact (mul_le_mul_of_nonneg_left h (A.factor_pos A.unstable_line n (γ a)).le).trans hb'

end Flows.Anosov.Relative
