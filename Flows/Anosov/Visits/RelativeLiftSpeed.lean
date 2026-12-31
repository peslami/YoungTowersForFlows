module

public import Flows.Anosov.Passages.PassageLength

/-! # Short stable lifts -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {r t : ℝ} {b : Chart M} {x : Coordinates}
    {u v z : ℝ × ℝ} {γ : ℝ → M}

/-- Speed bound.
Estimate the tangent length along a lifted segment. -/
def Speed (A : Flow M) (b : Chart M) (u v : ℝ × ℝ) (t r : ℝ) :=
  ∀ s ∈ Icc (0:ℝ) 1, let w := (side u v s,A.height b u v t s)
    A.len (b.symm w) (mfderiv Iᶜ I₃ b.symm w (v-u,-A.along b u v s)) ≤ r

/-- Small velocities in a chart.
Use continuity of the inverse chart on the tangent bundle. -/
theorem speed_near (hr : 0 < r) (hb : A.Adapted b) (hx : x ∈ b.target) :
    ∀ᶠ y : Coordinates × Coordinates in 𝓝 (x,0),
      A.len (b.symm y.1) (mfderiv Iᶜ I₃ b.symm y.1 y.2) ≤ r := by
  let := A.smooth
  let := A.metric
  let F := fun y : Coordinates × Coordinates =>
    A.len (b.symm y.1) (mfderiv Iᶜ I₃ b.symm y.1 y.2)
  have hg : ContinuousAt F (x,0) := by
    apply A.len_continuous
    let f : Coordinates × Coordinates → TangentBundle Iᶜ Coordinates :=
      (tangentBundleModelSpaceHomeomorph Iᶜ).symm
    have hf : Continuous f := (tangentBundleModelSpaceHomeomorph Iᶜ).symm.continuous
    have ht : ContinuousAt (tangentMap Iᶜ I₃ b.symm) (f (x,0)) :=
      (hb.2.2.1.contMDiffAt (b.open_target.mem_nhds hx)).continuousAt_tangentMap (by decide)
    exact ht.comp hf.continuousAt
  have hh : F (x,0) < r := by
    have h₀ : mfderiv Iᶜ I₃ b.symm x (0:Coordinates) = 0 := map_zero _
    simpa [F,len,h₀] using hr
  exact hg.eventually (ge_mem_nhds hh)

/-- Uniform speed control.
Let the two endpoints tend to a common disk point. -/
theorem small_speed (hr : 0 < r) {X : Type} {l : Filter X} {U V : X → ℝ × ℝ} {T : X → ℝ}
    (hb : A.Adapted b) (hz : (z,(0:ℝ)) ∈ b.target)
    (hu : Tendsto U l (𝓝 z)) (hv : Tendsto V l (𝓝 z)) (ht : Tendsto T l (𝓝 0)) :
    ∀ᶠ w in l, A.Inside b (U w) (V w) (T w) ∧ Speed A b (U w) (V w) (T w) r := by
  obtain ⟨ε,he,hh⟩ := Metric.mem_nhds_iff.mp (speed_near hr hb hz)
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

/-- Length from a speed bound.
Integrate the bound over the unit interval. -/
theorem length_of_speed
    (hv : ∀ t ∈ Ioo (0:ℝ) 1, A.len (γ t) (mfderiv I₁ I₃ γ t 1) ≤ r) :
    length A γ ≤ ENNReal.ofReal r := by
  let := A.metric
  unfold length
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  have hh : (∫⁻ _ in Ioo (0:ℝ) 1, ENNReal.ofReal r) = ENNReal.ofReal r := by
    rw [setLIntegral_const,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one]
  refine le_trans ?_ hh.le
  apply setLIntegral_mono measurable_const
  intro t ht
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hv t ht)

/-- Short stable arc.
Lift a transverse segment at fixed first label. -/
theorem speed_arc (hb : A.Adapted b) (h : A.Inside b u v t)
    (hv : Speed A b u v t r) (he : v.1 = u.1) :
    ∃ γ, Tangent A.stable γ ∧ γ 0 = b.symm (u,t) ∧
      γ 1 = b.symm (v,A.advance b u v t) ∧ length A γ ≤ ENNReal.ofReal r := by
  let T := A.height b u v t
  let γ := fun a => b.symm (side u v a,T a)
  have hg : ContMDiffOn I₁ I₃ 1 γ (Icc 0 1) := by
    have ht : ContDiff ℝ 1 (side u v) := by unfold side; fun_prop
    exact hb.2.2.1.comp (ht.contDiffOn.prodMk h.regular).contMDiffOn h.stays
  have h₀ : γ 0 = b.symm (u,t) := by simp [γ,T,height,side]
  have h₁ : γ 1 = b.symm (v,A.advance b u v t) := by simp [γ,T,advance,side]
  refine ⟨γ,⟨hg,?_⟩,h₀,h₁,length_of_speed ?_⟩
  · intro a ha
    have ht := (h.height_derivative (Ioo_subset_Icc_self ha)).hasDerivAt (Icc_mem_nhds ha.1 ha.2)
    have hp := h.stays a (Ioo_subset_Icc_self ha)
    refine (hb.stable (b.map_target hp)).mpr ⟨?_,?_⟩
    · exact (hb.segment (γ := γ) ht hp EventuallyEq.rfl).trans (add_neg_cancel _)
    have hh := congrArg Prod.fst (hb.velocity ht hp)
    exact (congrArg Prod.fst hh).trans (by rw [Prod.fst_sub,he,sub_self])
  intro a ha
  have ht := (h.height_derivative (Ioo_subset_Icc_self ha)).hasDerivAt (Icc_mem_nhds ha.1 ha.2)
  have hp := h.stays a (Ioo_subset_Icc_self ha)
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
  exact hv _ (Ioo_subset_Icc_self ha)

end Flows.Anosov.Relative
