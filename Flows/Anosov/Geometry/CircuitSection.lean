module

public import Flows.Anosov.Geometry.CircuitFundamental

/-! # Moving the disk by a variable time -/

@[expose] public section
open Manifold Bundle Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M) (b : Chart M)

/-- Shifted segment.
Move each point on the disk segment by the corresponding flow time. -/
def shifted (u v : ℝ × ℝ) (T : ℝ → ℝ) (s : ℝ) := A.act (T s) (disk b (side u v s))

/-- Evaluation along a curve.
Pair the normalized form with the derivative of the curve. -/
def evaluation (γ : ℝ → M) (s : ℝ) :=
  A.θ (γ s) (mfderiv I₁ I₃ γ s 1)

variable {A b} {u v : ℝ × ℝ} {T : ℝ → ℝ} {s r : ℝ}

/-- Invariance under a constant shift.
Use the chain rule and invariance of the form. -/
theorem evaluation_shift {γ η : ℝ → M} {t : ℝ} (h : MDifferentiableAt I₁ I₃ η s)
    (he : γ =ᶠ[𝓝 s] A.act t ∘ η) : A.evaluation γ s = A.evaluation η s := by
  unfold evaluation
  rw [he.mfderiv_eq]
  change A.θ (γ s) (tangentSpaceCast I₃ _ _ (mfderiv I₁ I₃ (A.act t ∘ η) s 1)) = _
  rw [θ_cast he.eq_of_nhds.symm,mfderiv_comp_apply s
    ((A.spatial t).mdifferentiable (by decide) _) h]
  exact A.θ_invariant t (η s) _

/-- Effect of a variable shift.
Remove the time at the base point before differentiating inside the original box. -/
theorem Adapted.shifted (hb : A.Adapted b) (ht : HasDerivAt T r s)
    (h : (side u v s,(0:ℝ)) ∈ b.target) :
    A.evaluation (A.shifted b u v T) s = A.along b u v s + r := by
  let F := fun a => (side u v a,T a - T s)
  have hh : F s ∈ b.target := by simpa [F] using h
  have hf : DifferentiableAt ℝ F s :=
    (side_deriv u v s).differentiableAt.prodMk (ht.sub_const _).differentiableAt
  have hd := (hb.back hh).comp s (mdifferentiableAt_iff_differentiableAt.mpr hf)
  have he : A.shifted b u v T =ᶠ[𝓝 s] A.act (T s) ∘ b.symm ∘ F := by
    filter_upwards [hf.continuousAt (b.open_target.mem_nhds hh)] with a ha
    change A.act (T a) (disk b (side u v a)) =
      A.act (T s) (b.symm (side u v a,T a - T s))
    rw [hb.2.2.2.1 _ _ ha,A.add,add_sub_cancel]
    rfl
  exact (evaluation_shift hd he).trans
    (hb.segment (ht.sub_const (T s)) hh EventuallyEq.rfl)

/-- Integral on the moved disk.
Evaluate the form along a side displaced by the given time function. -/
def moved (A : Flow M) (b : Chart M) (τ : ℝ × ℝ → ℝ) (u v : ℝ × ℝ) :=
  ∫ s in (0:ℝ)..1, A.evaluation (A.shifted b u v (τ ∘ side u v)) s

/-- Endpoint contribution.
The time shift contributes its final value minus its initial value. -/
theorem Adapted.moved (hb : A.Adapted b) {p q : M} {τ : ℝ × ℝ → ℝ}
    {L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
    (hl : ∀ x, L x ≤ A.stable x ⊔ A.unstable x) (hh : StrongSide b L p q u v)
    (hc : ContDiffOn ℝ 1 (τ ∘ side u v) (Icc 0 1)) :
    A.moved b τ u v = -((b q).2 - (b p).2) + (τ v - τ u) := by
  obtain ⟨hi,he⟩ := hb.strong_integral hl hh
  obtain ⟨γ,_,_,_,hz,_⟩ := hh
  let T := τ ∘ side u v
  have hd (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) : HasDerivAt T (deriv T a) a :=
    ((hc.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ha.1 ha.2)).hasDerivAt
  obtain ⟨hi',he'⟩ := endpoints hc hd
  have h₁ : (τ ∘ side u v) 1 = τ v := by simp [side]
  have h₀ : (τ ∘ side u v) 0 = τ u := by simp [side]
  refine Eq.trans (intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    (g := fun a => A.along b u v a + deriv T a) ?_) ?_
  · intro a ha
    apply hb.shifted (hd a ha)
    obtain ⟨hx,hz⟩ := hz a (Ioo_subset_Icc_self ha)
    have hx' := hb.base (u := (b (γ a)).1) (t := (b (γ a)).2) (b.map_source hx)
    change (b (γ a)).1 = side u v a at hz
    rwa [hz] at hx'
  rw [intervalIntegral.integral_add hi hi',he',h₁,h₀,he,neg_neg]

/-- Invariance of circulation.
The endpoint contributions cancel around the rectangle. Only the restrictions
of the shift to the four sides need to be continuously differentiable. -/
theorem Adapted.change_disk (hb : A.Adapted b) {p q r s p' : M} {x x' y y' : ℝ}
    (h₁ : StrongSide b A.unstable p q (x,y) (x',y))
    (h₂ : StrongSide b A.stable q r (x',y) (x',y'))
    (h₃ : StrongSide b A.unstable r s (x',y') (x,y'))
    (h₄ : StrongSide b A.stable s p' (x,y') (x,y))
    (τ : ℝ × ℝ → ℝ)
    (hc₁ : ContDiffOn ℝ 1 (τ ∘ side (x,y) (x',y)) (Icc 0 1))
    (hc₂ : ContDiffOn ℝ 1 (τ ∘ side (x',y) (x',y')) (Icc 0 1))
    (hc₃ : ContDiffOn ℝ 1 (τ ∘ side (x',y') (x,y')) (Icc 0 1))
    (hc₄ : ContDiffOn ℝ 1 (τ ∘ side (x,y') (x,y)) (Icc 0 1)) :
    -(A.moved b τ (x,y) (x',y) + A.moved b τ (x',y) (x',y') +
      A.moved b τ (x',y') (x,y') + A.moved b τ (x,y') (x,y)) =
      (A.coefficients b).time x x' y y' := by
  rw [hb.moved (fun _ => le_sup_right) h₁ hc₁,hb.moved (fun _ => le_sup_left) h₂ hc₂,
    hb.moved (fun _ => le_sup_right) h₃ hc₃,hb.moved (fun _ => le_sup_left) h₄ hc₄,
    ← hb.circulation h₁ h₂ h₃ h₄]
  ring

end Flows.Anosov.Flow
