module

public import Flows.Anosov.Plante.PlanteMetric

/-! # Endpoint contraction along short strong lifts -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.Plante
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
    {s t K c : ℝ} {b : Chart M} {x : Coordinates}
variable {u v z : ℝ × ℝ}

/-- Short lift.
Require the entire lift to lie in the chart with speed at most one. -/
structure ShortLift (A : Flow M) (b : Chart M) (u v : ℝ × ℝ) (t : ℝ) : Prop
    extends A.Inside b u v t where
  bound : ∀ s ∈ Icc (0:ℝ) 1, let w := (side u v s,A.height b u v t s)
    A.len (b.symm w) (mfderiv Iᶜ I₃ b.symm w (v-u,-A.along b u v s)) ≤ 1

/-- Smallness of nearby lifts.
Use uniform bounds along the segment as both endpoints approach one point. -/
theorem small {X : Type} {l : Filter X} {U V : X → ℝ × ℝ} {T : X → ℝ}
    (hb : A.Adapted b) (hz : (z,(0:ℝ)) ∈ b.target)
    (hu : Tendsto U l (𝓝 z)) (hv : Tendsto V l (𝓝 z)) (ht : Tendsto T l (𝓝 0)) :
    ∀ᶠ w in l, ShortLift A b (U w) (V w) (T w) := by
  obtain ⟨ε,he,hh⟩ := Metric.mem_nhds_iff.mp (chart_speed hb hz)
  filter_upwards [hb.inside hz hu hv ht,hb.close hz hu hv ht he,
    (hu.prodMk_nhds hv).eventually (hb.short hz he),
    (hu.prodMk_nhds hv).eventually (show ∀ᶠ w : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (z,z),
      dist w.2 w.1 < ε from
        (continuousAt_snd.dist continuousAt_fst).eventually (gt_mem_nhds (by simpa using he)))]
    with w h₁ h₂ h₃ h₄
  refine ⟨h₁,fun s hs => ?_⟩
  refine @hh ((side (U w) (V w) s,A.height b (U w) (V w) (T w) s),
    (V w-U w,-A.along b (U w) (V w) s)) ?_
  rw [mem_ball,Prod.dist_eq]
  refine max_lt (h₂ s hs) ?_
  rw [Prod.dist_eq]
  change max (dist (V w-U w) 0) (dist (-A.along b (U w) (V w) s) 0) < ε
  rw [dist_zero_right,← dist_eq_norm,Real.dist_eq,sub_zero,abs_neg]
  exact max_lt h₄ (h₃ s hs).2.2

/-- Contraction along a lift.
Verify the velocity condition on the open parameter interval and integrate. -/
theorem ShortLift.contract (h : ShortLift A b u v t) (hb : A.Adapted b)
    (hc : Contracts A L s K)
    (hl : ∀ p ∈ b.source, ∀ w, A.θ p w = 0 → (Adapted.chartVector b p w).1 = v-u → w ∈ L p) :
    dist (A.act s (b.symm (u,t))) (A.act s (b.symm (v,A.advance b u v t))) ≤ K := by
  let T := A.height b u v t
  let γ := fun a => b.symm (side u v a,T a)
  have hg : ContMDiffOn I₁ I₃ 1 γ (Icc 0 1) := by
    have ht : ContDiff ℝ 1 (side u v) := by unfold side; fun_prop
    exact hb.2.2.1.comp (ht.contDiffOn.prodMk h.regular).contMDiffOn h.stays
  have h₀ : γ 0 = b.symm (u,t) := by simp [γ,T,height,side]
  have h₁ : γ 1 = b.symm (v,A.advance b u v t) := by simp [γ,T,advance,side]
  rw [← h₀,← h₁]
  apply hc.bound hg
  intro a ha
  have ht := (h.height_derivative (Ioo_subset_Icc_self ha)).hasDerivAt (Icc_mem_nhds ha.1 ha.2)
  have hp := h.stays a (Ioo_subset_Icc_self ha)
  constructor
  · apply hl _ (b.map_target hp)
    · exact (hb.segment (γ := γ) ht hp EventuallyEq.rfl).trans (add_neg_cancel _)
    exact congrArg Prod.fst (hb.velocity ht hp)
  have hf := (side_deriv u v a).hasFDerivAt.prodMk ht.hasFDerivAt
  have hm := mfderiv_comp_apply a (hb.back hp)
    (mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt) 1
  rw [mfderiv_eq_fderiv,hf.fderiv] at hm
  have he : mfderiv I₁ I₃ γ a 1 =
      mfderiv Iᶜ I₃ b.symm (side u v a,T a) (v-u,-A.along b u v a) := by
    refine hm.trans ?_
    change mfderiv Iᶜ I₃ b.symm (side u v a,T a)
      ((1:ℝ) • (v-u),(1:ℝ) • -A.along b u v a) = _
    rw [one_smul,one_smul]
  rw [he]
  exact h.bound _ (Ioo_subset_Icc_self ha)

/-- Stable estimate.
Fix the unstable coordinate and evolve forward. -/
theorem ShortLift.stable (h : ShortLift A b u v t) (hb : A.Adapted b)
    (hc : Contracts A A.stable s K) (he : v.1 = u.1) :
    dist (A.act s (b.symm (u,t))) (A.act s (b.symm (v,A.advance b u v t))) ≤ K := by
  apply h.contract hb hc
  intro p hp w hw hv
  exact (hb.stable hp).mpr ⟨hw,by rw [hv,Prod.fst_sub,he,sub_self]⟩

/-- Unstable estimate.
Fix the stable coordinate and evolve backward. -/
theorem ShortLift.unstable (h : ShortLift A b u v t) (hb : A.Adapted b)
    (hc : Contracts A A.unstable s K) (he : v.2 = u.2) :
    dist (A.act s (b.symm (u,t))) (A.act s (b.symm (v,A.advance b u v t))) ≤ K := by
  apply h.contract hb hc
  intro p hp w hw hv
  exact (hb.unstable hp).mpr ⟨hw,by rw [hv,Prod.snd_sub,he,sub_self]⟩

end Flows.Anosov.Flow.Plante
