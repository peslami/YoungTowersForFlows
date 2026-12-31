module

public import Flows.Anosov.Geometry.CircuitPull
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Time accumulated on a strong lift -/

@[expose] public section
open Manifold Bundle Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace Flows.Anosov.Flow
open Circulation
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}

/-- Endpoint identity.
Use regularity on the closed interval and the derivative identity in the interior. -/
theorem endpoints {T f : ℝ → ℝ} (ht : ContDiffOn ℝ 1 T (Icc 0 1))
    (hd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt T (f s) s) :
    IntervalIntegrable f volume 0 1 ∧ (∫ s in (0:ℝ)..1, f s) = T 1 - T 0 := by
  have hc := ht.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl
  have hi : IntervalIntegrable (derivWithin T (Icc 0 1)) volume 0 1 :=
    (show ContinuousOn _ (uIcc (0:ℝ) 1) from by rwa [uIcc_of_le zero_le_one]).intervalIntegrable
  have hf : IntervalIntegrable f volume 0 1 := by
    refine hi.congr_uIoo ?_
    rw [uIoo_of_le zero_le_one]
    intro s hs
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2),(hd s hs).deriv]
  exact ⟨hf,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one ht.continuousOn hd hf⟩

/-- Time added on a strong lift.
Integrate the negative of the form along the projected segment. -/
theorem Adapted.strong_integral (hb : A.Adapted b) {p q : M} {u v : ℝ × ℝ}
    {L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
    (hl : ∀ x, L x ≤ A.stable x ⊔ A.unstable x) (h : StrongSide b L p q u v) :
    IntervalIntegrable (A.along b u v) volume 0 1 ∧
      (b q).2 - (b p).2 = -(∫ s in (0:ℝ)..1, A.along b u v s) := by
  obtain ⟨γ,hp,hq,hc,hs,ht⟩ := h
  have hT : ContDiffOn ℝ 1 (fun a => (b (γ a)).2) (Icc 0 1) :=
    (hb.2.1.comp hc (fun a ha => (hs a ha).1)).contDiffOn.snd
  obtain ⟨hi,he⟩ := endpoints hT (f := fun s => -A.along b u v s)
    (fun s h => hb.side_derivative hc hs h (hl _ (ht s h)))
  rw [hp,hq,intervalIntegral.integral_neg] at he
  change IntervalIntegrable (-(A.along b u v)) volume 0 1 at hi
  exact ⟨by simpa using hi.neg,he.symm⟩

/-- Affine parametrization.
The change of variable accounts for either orientation. -/
theorem parameter (f : ℝ → ℝ) (a b : ℝ) :
    (∫ s in (0:ℝ)..1, (b-a) * f ((b-a)*s+a)) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] using
    (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) f (b-a) a)

/-- Projected unstable side.
Keep the stable coordinate fixed. -/
theorem integral_x (A : Flow M) (b : Chart M) (x x' y : ℝ) :
    (∫ s in (0:ℝ)..1, A.along b (x,y) (x',y) s) =
      ∫ a in x..x', (A.coefficients b).P a y := by
  refine Eq.trans ?_ (parameter (fun a => (A.coefficients b).P a y) x x')
  apply intervalIntegral.integral_congr
  intro s _
  have he : side (x,y) (x',y) s = ((x'-x)*s+x,y) := by
    ext <;> simp [side] <;> ring
  have hd : (x',y) - (x,y) = (x'-x) • ((1,0) : ℝ × ℝ) := by ext <;> simp
  rw [along,he,hd,map_smul]
  rfl

/-- Projected stable side.
Keep the unstable coordinate fixed. -/
theorem integral_y (A : Flow M) (b : Chart M) (x y y' : ℝ) :
    (∫ s in (0:ℝ)..1, A.along b (x,y) (x,y') s) =
      ∫ a in y..y', (A.coefficients b).Q x a := by
  refine Eq.trans ?_ (parameter ((A.coefficients b).Q x) y y')
  apply intervalIntegral.integral_congr
  intro s _
  have he : side (x,y) (x,y') s = (x,(y'-y)*s+y) := by
    ext <;> simp [side] <;> ring
  have hd : (x,y') - (x,y) = (y'-y) • ((0,1) : ℝ × ℝ) := by ext <;> simp
  rw [along,he,hd,map_smul]
  rfl

/-- For Lemma 11.2. Time added on a circuit.
Traverse the unstable, stable, reversed unstable and reversed stable sides in this order. -/
theorem Adapted.circulation (hb : A.Adapted b) {p q r s p' : M} {x x' y y' : ℝ}
    (h₁ : StrongSide b A.unstable p q (x,y) (x',y))
    (h₂ : StrongSide b A.stable q r (x',y) (x',y'))
    (h₃ : StrongSide b A.unstable r s (x',y') (x,y'))
    (h₄ : StrongSide b A.stable s p' (x,y') (x,y)) :
    (b p').2 - (b p).2 = (A.coefficients b).time x x' y y' := by
  have e₁ := (hb.strong_integral (fun _ => le_sup_right) h₁).2
  have e₂ := (hb.strong_integral (fun _ => le_sup_left) h₂).2
  have e₃ := (hb.strong_integral (fun _ => le_sup_right) h₃).2
  have e₄ := (hb.strong_integral (fun _ => le_sup_left) h₄).2
  rw [integral_x] at e₁ e₃
  rw [integral_y] at e₂ e₄
  rw [Form.oriented]
  linarith

end Flows.Anosov.Flow
