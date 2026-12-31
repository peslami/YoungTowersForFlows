module

public import Flows.Anosov.Passages.PassageValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Composition with a twice differentiable map -/

@[expose] public section
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage.Mixed
open Charts
variable {p : ℝ × ℝ} {u v f k l : ℝ × ℝ → ℝ} {η : ℝ}

/-- Mixed derivative after composition.
Combine the second differential with the two original mixed derivatives. -/
def chain (f u v k l : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  fderiv ℝ (fderiv ℝ f) (u z,v z) (dx u z,dx v z) (dy u z,dy v z) +
    fderiv ℝ f (u z,v z) (k z,l z)

/-- First derivatives of the composition.
Apply the differential to each of the two coordinate directions. -/
theorem directions (hu : ContDiffAt ℝ 1 u p) (hv : ContDiffAt ℝ 1 v p)
    (hf : ContDiffAt ℝ 1 f (u p,v p)) :
    dx (fun z => f (u z,v z)) p = fderiv ℝ f (u p,v p) (dx u p,dx v p) ∧
    dy (fun z => f (u z,v z)) p = fderiv ℝ f (u p,v p) (dy u p,dy v p) := by
  have hc := hf.comp (f := fun z => (u z,v z)) p (hu.prodMk hv)
  have hd := (hf.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨(partials hc).1.unique (hd.comp_hasDerivAt p.1
    ((partials hu).1.prodMk (partials hv).1)),
    (partials hc).2.1.unique (hd.comp_hasDerivAt p.2
      ((partials hu).2.1.prodMk (partials hv).2.1))⟩

/-- Chain rule for mixed partials.
Use symmetry of the outer second differential to identify the two orders. -/
theorem Both.comp (h₁ : Both u k p) (h₂ : Both v l p)
    (hu : ContDiffAt ℝ 1 u p) (hv : ContDiffAt ℝ 1 v p)
    (hf : ContDiffAt ℝ 2 f (u p,v p)) :
    Both (fun z => f (u z,v z)) (chain f u v k l) p := by
  have h := (hu.prodMk hv).continuousAt.eventually (hf.eventually (by simp))
  have hs : ∀ᶠ z in 𝓝 p,
      dx (fun z => f (u z,v z)) z = fderiv ℝ f (u z,v z) (dx u z,dx v z) ∧
      dy (fun z => f (u z,v z)) z = fderiv ℝ f (u z,v z) (dy u z,dy v z) := by
    filter_upwards [hu.eventually (by simp),hv.eventually (by simp),h] with z hz hw hf
    exact directions hz hw (hf.of_le (by norm_num))
  filter_upwards [h₁,h₂,hu.eventually (by simp),hv.eventually (by simp),
    h,eventually_eventually_nhds.mpr hs] with z h₁ h₂ hu hv hf hs
  have hd := ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
    one_ne_zero).hasFDerivAt
  constructor
  · have ht : Tendsto (fun t => (t,z.2)) (𝓝 z.1) (𝓝 z) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have he := hd.comp_hasDerivAt z.1 ((partials hu).1.prodMk (partials hv).1)
    exact (he.clm_apply (h₁.1.prodMk h₂.1)).congr_of_eventuallyEq
      ((ht.eventually hs).mono fun _ hz => hz.2)
  have ht : Tendsto (fun t => (z.1,t)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he := hd.comp_hasDerivAt z.2 ((partials hu).2.1.prodMk (partials hv).2.1)
  unfold chain
  rw [hf.isSymmSndFDerivAt (by simp) (dx u z,dx v z) (dy u z,dy v z)]
  exact (he.clm_apply (h₁.2.prodMk h₂.2)).congr_of_eventuallyEq
    ((ht.eventually hs).mono fun _ hz => hz.1)

end Flows.Anosov.Passage.Mixed
