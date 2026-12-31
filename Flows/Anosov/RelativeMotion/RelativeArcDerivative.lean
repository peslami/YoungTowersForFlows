module

public import Flows.Anosov.RelativeMotion.RelativeStopping

/-! # Terminal derivative of the first coordinate -/

@[expose] public section
open Set Filter Manifold
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Flow.Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b c : Chart M} {p : M} {V : Volume M} {T J : ℝ}
    {f g : ℝ → ℝ} {F : Coordinates → Coordinates} {z : Coordinates}

/-- Differentiating the first label.
Use the fixed-time derivative on the transported tangent vector. -/
theorem first_deriv (hb : A.Adapted b) (hp : p ∈ b.source) (hc : A.Adapted c)
    (hq : A.act T p ∈ c.source)
    (hf : DifferentiableAt ℝ f (b p).1.1) (hg : DifferentiableAt ℝ g (b p).1.2)
    (he : ∀ᶠ w in 𝓝 (b p), (flight A b c T w).1 = (f w.1.1,g w.1.2)) (v : TangentSpace I₃ p) :
    (chartVector c (A.act T p) (mfderiv I₃ I₃ (A.act T) p v)).1 =
      (deriv f (b p).1.1 * (chartVector b p v).1.1,
        deriv g (b p).1.2 * (chartVector b p v).1.2) := by
  have ht := ((A.spatial T).mdifferentiable (by decide) p)
  have hd := (hc.forward hq).comp p ht
  have hu := hb.back (b.map_source hp)
  have hh : MDifferentiableAt Iᶜ Iᶜ (flight A b c T) (b p) :=
    (show MDifferentiableAt I₃ Iᶜ (c ∘ A.act T) (b.symm (b p)) by rw [b.left_inv hp]; exact hd).comp _ hu
  have hr := mfderiv_comp_apply_of_eq (b p) hd hu (b.left_inv hp)
    (mfderiv I₃ Iᶜ b p v)
  rw [hb.left hp,mfderiv_comp_apply p (hc.forward hq) ht,mfderiv_eq_fderiv] at hr
  exact (congrArg Prod.fst hr.symm).trans
    (Passage.projected (mdifferentiableAt_iff_differentiableAt.mp hh) hf hg he _)

/-- Lower bound for expansion.
Compare unstable growth to the derivative of the final horizontal coordinate. -/
theorem first_lower {n : ℕ} {S : Itinerary A n} {C : ℝ} (hC : 0 ≤ C)
    (hp : S.follows p) (h₀ : Compares A (S.W 0).b C p)
    (h₁ : Compares A (S.W n).b C (A.act n p)) :
    A.un n p ≤ (C : ℝ)^2 * abs (deriv (coord S.f n) ((S.W 0).b p).1.1) := by
  obtain ⟨U,v,_,hu,_,hv⟩ := A.unstable_line p
  obtain ⟨hn,hu'⟩ := hv _ hu
  have hm : v p ∈ A.unstable p := by rw [hu']; exact Submodule.mem_span_singleton_self _
  have hq := hp.1 n le_rfl
  obtain ⟨hf,hg⟩ := S.diff hp le_rfl
  have he : (chartVector (S.W n).b (A.act n p) (A.push n p (v p))).1.1 =
      deriv (coord S.f n) ((S.W 0).b p).1.1 * (chartVector (S.W 0).b p (v p)).1.1 :=
    congrArg Prod.fst (first_deriv (S.W 0).adapted (S.start hp).1 (S.W n).adapted hq.1
      hf hg (S.iterate hp le_rfl) (v p))
  have hh := (h₁ (A.push n p (v p)) ((A.invariant n p (v p)).2.mp hm)).1
  rw [he,abs_mul] at hh
  apply le_of_mul_le_mul_right _ (A.len_pos _ hn)
  rw [un,← A.factor_spec A.unstable_line n p (v p) hm]
  refine hh.trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h₀ _ hm).2 (abs_nonneg _)) hC).trans_eq ?_
  ring

end Flows.Anosov.Relative
