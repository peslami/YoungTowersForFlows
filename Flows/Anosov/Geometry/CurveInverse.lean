module

public import Flows.Anosov.Geometry.CurveHolder
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Hölder derivative estimates for inverses -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Charts.HolderDerivative
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {η : ℝ} {f : E → F} {g : F → E} {x : E} {y : F}

/-- Equality near the base point.
Restrict both arguments to the set on which the maps agree. -/
theorem congr {h : E → F} (hf : HolderDerivative η f x) (he : h =ᶠ[𝓝 x] f) :
    HolderDerivative η h x := by
  obtain ⟨C,hC,h⟩ := hf.2
  refine ⟨hf.1.congr_of_eventuallyEq he,C,hC,?_⟩
  filter_upwards [continuousAt_fst he.eventually_nhds,
    continuousAt_snd he.eventually_nhds,h] with p hp hq hr
  rw [Filter.EventuallyEq.fderiv_eq hp,Filter.EventuallyEq.fderiv_eq hq]
  exact hr

/-- Product of regular maps.
Estimate the derivative of each component separately. -/
theorem prodMk {h : E → G} (hf : HolderDerivative η f x) (hg : HolderDerivative η h x) :
    HolderDerivative η (fun z => (f z,h z)) x := by
  obtain ⟨A,hA,ha⟩ := hf.2
  obtain ⟨B,hB,hb⟩ := hg.2
  have he : ∀ᶠ z in 𝓝 x, fderiv ℝ (fun z => (f z,h z)) z =
      (fderiv ℝ f z).prod (fderiv ℝ h z) := by
    filter_upwards [hf.1.eventually (by simp),hg.1.eventually (by simp)] with z hz hz'
    exact ((hz.differentiableAt one_ne_zero).hasFDerivAt.prodMk
      (hz'.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  refine ⟨hf.1.prodMk hg.1,max A B,by positivity,?_⟩
  filter_upwards [continuousAt_fst he,continuousAt_snd he,ha,hb] with p hp hq h₁ h₂
  rw [hp,hq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  change ‖((fderiv ℝ f p.1-fderiv ℝ f p.2) v,(fderiv ℝ h p.1-fderiv ℝ h p.2) v)‖ ≤ _
  rw [Prod.norm_def]
  exact max_le (((fderiv ℝ f p.1-fderiv ℝ f p.2).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity))) (norm_nonneg _)))
    (((fderiv ℝ h p.1-fderiv ℝ h p.2).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity))) (norm_nonneg _)))

/-- Difference of two inverses.
Factor the difference through the two inverse maps. -/
theorem inverse_gap {P Q : E →L[ℝ] F} {R S : F →L[ℝ] E}
    (h₁ : R.comp P = ContinuousLinearMap.id ℝ E)
    (h₂ : Q.comp S = ContinuousLinearMap.id ℝ F) :
    ‖R-S‖ ≤ ‖R‖ * ‖Q-P‖ * ‖S‖ := by
  have he : R-S = (R.comp (Q-P)).comp S := by
    ext v
    have hp : R (P (S v)) = S v := DFunLike.congr_fun h₁ _
    have hq : Q (S v) = v := DFunLike.congr_fun h₂ _
    simp only [ContinuousLinearMap.comp_apply,sub_apply,map_sub,hp,hq]
  rw [he]
  exact ((R.comp (Q-P)).opNorm_comp_le S).trans
    (mul_le_mul_of_nonneg_right (R.opNorm_comp_le _) (norm_nonneg _))

/-- Regularity of a local inverse.
Differentiate both inverse identities before comparing derivatives. -/
theorem inverse (hf : HolderDerivative η f (g y)) (hg : ContDiffAt ℝ 1 g y)
    (he : 0 ≤ η) (hL : g ∘ f =ᶠ[𝓝 (g y)] id) (hR : f ∘ g =ᶠ[𝓝 y] id) :
    HolderDerivative η g y := by
  obtain ⟨K,V,hV,h⟩ := bounded_lipschitz hg
  have hK := (norm_nonneg _).trans (h _ (mem_of_mem_nhds hV)).1
  obtain ⟨C,hC,hc⟩ := hf.2
  let D := fderiv ℝ g
  let A := fun z => fderiv ℝ f (g z)
  let M := ‖D y‖+1
  have hM : 0 ≤ M := by unfold M; positivity
  have h₀ : ∀ᶠ z in 𝓝 y, ‖D z‖ ≤ M ∧
      (D z).comp (A z) = ContinuousLinearMap.id ℝ E ∧
      (A z).comp (D z) = ContinuousLinearMap.id ℝ F := by
    filter_upwards [hg.eventually (by simp),hg.continuousAt.eventually
        (hf.1.eventually (by simp)),hg.continuousAt.eventually hL.eventually_nhds,
        hR.eventually_nhds,(hg.continuousAt_fderiv one_ne_zero).norm.eventually
        (ge_mem_nhds (show ‖D y‖ < M by unfold M; linarith))] with z hz hz' hl hr hm
    have hr' : f ∘ g =ᶠ[𝓝 z] id := hr
    have hl' : g ∘ f =ᶠ[𝓝 (g z)] id := hl
    have hh := hz.differentiableAt one_ne_zero
    have hh' := hz'.differentiableAt one_ne_zero
    have hv : f (g z) = z := hr'.eq_of_nhds
    have hh₁ := (show DifferentiableAt ℝ g (f (g z)) by rwa [hv])
    have h₁ := hl'.fderiv_eq (𝕜 := ℝ)
    have h₂ := hr'.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ hh₁ hh',fderiv_id,hv] at h₁
    rw [fderiv_comp _ hh' hh,fderiv_id] at h₂
    exact ⟨hm,h₁,h₂⟩
  have hp : ContinuousAt (fun z : F × F => (g z.2,g z.1)) (y,y) :=
    (hg.continuousAt.comp continuousAt_snd).prodMk (hg.continuousAt.comp continuousAt_fst)
  refine ⟨hg,M*C*K^η*M,by positivity,?_⟩
  filter_upwards [continuousAt_fst hV,continuousAt_snd hV,continuousAt_fst h₀,
    continuousAt_snd h₀,hp.eventually hc] with z h₁ h₂ h₃ h₄ h₅
  have h₆ : ‖A z.2-A z.1‖ ≤ C * (K*‖z.1-z.2‖)^η := by
    have hl := (h z.2 h₂).2 _ h₁
    rw [norm_sub_rev z.2] at hl
    exact h₅.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hl he) hC)
  calc
    _ ≤ M * (C * (K*‖z.1-z.2‖)^η) * M := (inverse_gap h₃.2.1 h₄.2.2).trans
        (mul_le_mul (mul_le_mul h₃.1 h₆ (norm_nonneg _) hM) h₄.1
          (norm_nonneg _) (by positivity))
    _ = _ := by rw [Real.mul_rpow hK (norm_nonneg _)]; ring

/-- Local inversion.
Apply the inverse function theorem and retain the Hölder exponent. -/
theorem invert [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hf : HolderDerivative η f x) (he : 0 ≤ η)
    (hi : Function.Bijective (fderiv ℝ f x)) :
    ∃ g : F → E, HolderDerivative η g (f x) ∧ g (f x) = x ∧
      g ∘ f =ᶠ[𝓝 x] id ∧ f ∘ g =ᶠ[𝓝 (f x)] id := by
  let e := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hi).toContinuousLinearEquiv
  have hd : HasFDerivAt f e.toContinuousLinearMap x :=
    (hf.1.differentiableAt one_ne_zero).hasFDerivAt
  let b := hf.1.toOpenPartialHomeomorph f hd one_ne_zero
  have hx : x ∈ b.source := hf.1.mem_toOpenPartialHomeomorph_source hd one_ne_zero
  have hy : f x ∈ b.target := b.map_source hx
  have hL : b.symm ∘ f =ᶠ[𝓝 x] id :=
    eventuallyEq_of_mem (b.open_source.mem_nhds hx) fun _ hy => b.left_inv hy
  have hR : f ∘ b.symm =ᶠ[𝓝 (f x)] id :=
    eventuallyEq_of_mem (b.open_target.mem_nhds hy) fun _ hy => b.right_inv hy
  have hv : b.symm (f x) = x := b.left_inv hx
  exact ⟨b.symm,inverse (by rw [hv]; exact hf) (hf.1.to_localInverse hd one_ne_zero)
    he (by rw [hv]; exact hL) hR,hv,hL,hR⟩

end Flows.Anosov.Charts.HolderDerivative
