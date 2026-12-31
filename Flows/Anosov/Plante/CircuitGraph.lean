module

public import Flows.Anosov.Plante.CircuitAtlas
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Projection of plaques tangent to the strong plane -/

@[expose] public section
open Manifold Bundle Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {f : ℝ × ℝ → M} {u : ℝ × ℝ}

/-- Projection of a plaque.
Read its two disk coordinates in an adapted chart. -/
def project (b : Chart M) (f : ℝ × ℝ → M) (u : ℝ × ℝ) := (b (f u)).1

open Adapted

/-- Change of base point by equality.
Identify the two copies of the same tangent space. -/
theorem Adapted.chartVector_cast (b : Chart M) {p q : M} (e : p = q) (w : TangentSpace I₃ p) :
    chartVector b q (tangentSpaceCast I₃ p q w) = chartVector b p w := by
  subst q
  rfl

/-- Derivative in coordinates.
Compose the plaque differential with the chart differential. -/
theorem Adapted.derivative (hb : A.Adapted b) (hp : f u ∈ b.source)
    (hf : MDifferentiableAt I₂ I₃ f u) (v : ℝ × ℝ) :
    fderiv ℝ (b ∘ f) u v = chartVector b (f u) (mfderiv I₂ I₃ f u v) := by
  have hm := mfderiv_comp_apply u (hb.forward hp) hf v
  rw [mfderiv_eq_fderiv] at hm
  exact hm

/-- Differential of the projection.
Keep the horizontal components of the chart vector. -/
theorem Adapted.projection (hb : A.Adapted b) (hp : f u ∈ b.source)
    (hf : MDifferentiableAt I₂ I₃ f u) (v : ℝ × ℝ) :
    fderiv ℝ (project b f) u v = (chartVector b (f u) (mfderiv I₂ I₃ f u v)).1 := by
  have h := mdifferentiableAt_iff_differentiableAt.mp ((hb.forward hp).comp u hf)
  have e := DFunLike.congr_fun h.hasFDerivAt.fst.fderiv v
  exact e.trans (congrArg Prod.fst (hb.derivative hp hf v))

/-- Surjectivity of the projected differential.
Choose the time component so the resulting tangent vector lies in the strong plane. -/
theorem Adapted.projected_onto (hb : A.Adapted b) (hp : f u ∈ b.source)
    (hf : MDifferentiableAt I₂ I₃ f u)
    (hr : (mfderiv I₂ I₃ f u).range = A.stable (f u) ⊔ A.unstable (f u)) :
    Function.Surjective (fderiv ℝ (project b f) u) := by
  intro v
  let z := b (f u)
  let r := -A.pull b z.1 v
  let w : TangentSpace I₃ (f u) := mfderiv Iᶜ I₃ b.symm z (v,r)
  have hz := b.map_source hp
  have hw : A.θ (f u) w = 0 := by
    have ht := hb.pull (u := z.1) (t := z.2) hz v r
    exact (θ_cast (A := A) (b.left_inv hp) _).trans (ht.trans (add_neg_cancel _))
  rw [A.θ_zero_iff,← hr] at hw
  obtain ⟨a,ha⟩ := hw
  refine ⟨a,(hb.projection hp hf a).trans ?_⟩
  have h₁ : chartVector b (f u) w = (v,r) := by
    have h₂ := hb.right hz (v,r)
    exact (chartVector_cast b (b.left_inv hp) _).trans h₂
  exact congrArg Prod.fst ((congrArg (chartVector b (f u)) ha).trans h₁)

/-- Local inverse of the projection.
Apply the inverse function theorem on the disk. -/
theorem Adapted.inverse {F : ℝ × ℝ → ℝ × ℝ} (hc : ContDiffAt ℝ 1 F u)
    (hs : Function.Surjective (fderiv ℝ F u)) :
    ∃ g : ℝ × ℝ → ℝ × ℝ, g (F u) = u ∧ ContinuousAt g (F u) ∧
      ∀ᶠ z in 𝓝 (F u), DifferentiableAt ℝ g z ∧ F (g z) = z := by
  let L := (fderiv ℝ F u).toLinearMap
  have hinj : Function.Injective L := LinearMap.injective_iff_surjective.mpr hs
  let E := (LinearEquiv.ofBijective L ⟨hinj,hs⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt F E.toContinuousLinearMap u :=
    (hc.differentiableAt one_ne_zero).hasFDerivAt
  have hi := hc.to_localInverse hd one_ne_zero
  have he := hc.hasStrictFDerivAt hd one_ne_zero
  refine ⟨_,hc.localInverse_apply_image hd one_ne_zero,hi.continuousAt,?_⟩
  filter_upwards [hi.eventually (by decide),he.eventually_right_inverse] with z hz h'
  exact ⟨hz.differentiableAt one_ne_zero,h'⟩

/-- Derivative of the graph height.
The negative height furnishes a primitive of the transverse one-form. -/
theorem Adapted.graph_deriv (hb : A.Adapted b)
    (hp : f u ∈ b.source) (hf : MDifferentiableAt I₂ I₃ f u)
    (hr : (mfderiv I₂ I₃ f u).range = A.stable (f u) ⊔ A.unstable (f u))
    {g : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (hg : DifferentiableAt ℝ g z)
    (he : g z = u) (hi : project b f ∘ g =ᶠ[𝓝 z] id) :
    HasFDerivAt (fun a => -(b (f (g a))).2) ((A.coefficients b).linear z) z := by
  subst u
  have hm := mdifferentiableAt_iff_differentiableAt.mp ((hb.forward hp).comp (g z) hf)
  have hd := (hm.hasFDerivAt.comp z hg.hasFDerivAt).snd.neg
  refine hd.congr_fderiv (ContinuousLinearMap.ext (fun v => ?_))
  have e₁ : (b (f (g z))).1 = z := hi.eq_of_nhds
  have e₂ : fderiv ℝ (project b f) (g z) (fderiv ℝ g z v) = v := by
    have h := hi.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z (show DifferentiableAt ℝ (project b f) (g z) from hm.fst) hg,fderiv_id] at h
    exact DFunLike.congr_fun h v
  let a := fderiv ℝ g z v
  let w := mfderiv I₂ I₃ f (g z) a
  have hw : w ∈ A.stable (f (g z)) ⊔ A.unstable (f (g z)) := by
    rw [← hr]
    exact ⟨a,rfl⟩
  have hz := A.θ_zero hw
  have hu : (chartVector b (f (g z)) w).1 = v :=
    (hb.projection hp hf a).symm.trans e₂
  rw [hb.coordinates hp,e₁,hu] at hz
  change -(fderiv ℝ (b ∘ f) (g z) a).2 = _
  exact (congrArg (fun c : Coordinates => -c.2) (hb.derivative hp hf a)).trans
    (eq_neg_of_add_eq_zero_left hz).symm


end Flows.Anosov.Flow
