module

public import Flows.Anosov.Scales.ScalesBand
public import Flows.Anosov.RelativeMotion.RelativeRestop
public import Flows.Anosov.Sections.SectionReverseBox

/-! # Derivatives along the two coordinate directions -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n m : ℕ} {l l' x y C : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

open Manifold Flow.Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)

/-- Vertical comparison.
Compare stable speed to the vertical coordinate derivative. -/
def Vertical (A : Flow M) (b : Chart M) (C : ℝ) (p : M) :=
  ∀ v ∈ A.stable p, A.len p v ≤ C * |(chartVector b p v).1.2| ∧
    |(chartVector b p v).1.2| ≤ C * A.len p v

/-- Common axis bounds.
Use the reversed chart to obtain the vertical estimate. -/
theorem axes (P : Parameters A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ U ∈ P.s, ∀ p ∈ U.outerBox,
      Compares A U.b C p ∧ Vertical A U.b C p := by
  classical
  obtain ⟨D,hD,hd⟩ := arc_scale P.s P.nonempty
  have h (U : Box A) := compact_scale (reverse_adapted U.adapted) U.compact_outer
    (fun _ hp => ⟨hp.1,mem_univ _⟩)
  choose B hB hb using h
  obtain ⟨V,_,hv⟩ := Finset.exists_max_image P.s B P.nonempty
  refine ⟨max D (B V),hD.trans (le_max_left _ _),?_⟩
  intro U hU p hp
  refine ⟨(hd U hU p hp).mono (le_max_left _ _),?_⟩
  intro v hw
  have hv' := ((hb U p hp).mono ((hv U hU).trans (le_max_right D (B V)))) v hw
  have hf : ContMDiff Iᶜ Iᶜ 1 reverseLabels := reverseLabels.contDiff.contMDiff
  have he : chartVector (reverseBox U.b) p v = reverseLabels (chartVector U.b p v) := by
    have hh := mfderiv_comp_apply p (hf.mdifferentiable one_ne_zero (U.b p))
      (U.adapted.forward hp.1) v
    rw [mfderiv_eq_fderiv,reverseLabels.hasFDerivAt.fderiv] at hh
    exact hh
  rw [he] at hv'
  exact hv'

/-- Second derivative factor.
Bound the derivative of the second coordinate by stable expansion. -/
theorem second_derivative {S : Itinerary A n} {p : M} (hC : 0 ≤ C) (hp : S.follows p)
    (h₀ : Vertical A (S.W 0).b C p) (h₁ : Vertical A (S.W n).b C (A.act n p)) :
    A.st n p ≤ (C : ℝ)^2 * |deriv (coord S.g n) ((S.W 0).b p).1.2| ∧
    |deriv (coord S.g n) ((S.W 0).b p).1.2| ≤ (C : ℝ)^2 * A.st n p := by
  obtain ⟨U,v,_,hu,_,hv⟩ := A.stable_line p
  obtain ⟨hn,hu'⟩ := hv _ hu
  have hm : v p ∈ A.stable p := by rw [hu']; exact Submodule.mem_span_singleton_self _
  have hq := hp.1 n le_rfl
  obtain ⟨hf,hg⟩ := S.diff hp le_rfl
  have he : (chartVector (S.W n).b (A.act n p) (A.push n p (v p))).1.2 =
      deriv (coord S.g n) ((S.W 0).b p).1.2 * (chartVector (S.W 0).b p (v p)).1.2 :=
    congrArg Prod.snd (first_deriv (S.W 0).adapted (S.start hp).1 (S.W n).adapted hq.1
      hf hg (S.iterate hp le_rfl) (v p))
  have hh := h₁ (A.push n p (v p)) ((A.invariant n p (v p)).1.mp hm)
  rw [he,abs_mul,A.factor_spec A.stable_line n p (v p) hm] at hh
  constructor
  · apply le_of_mul_le_mul_right _ (A.len_pos _ hn)
    refine hh.1.trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h₀ _ hm).2 (abs_nonneg _)) hC).trans_eq ?_
    ring
  have hz := ((S.W 0).adapted.stable_slope (S.start hp).1 hn hm).1
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hz)
  refine hh.2.trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h₀ _ hm).1 (A.factor_pos A.stable_line _ _).le) hC).trans_eq ?_
  unfold st
  ring

/-- Both derivatives.
Use uniform comparison constants on the finite atlas. -/
theorem derivatives (P : Parameters A) :
    ∃ K > 0, ∀ n (Q : Band P n l), ∀ x ∈ Icc Q.a Q.b, ∀ y ∈ Icc Q.c Q.d,
      let p := disk Q.U.b (x,y)
      A.un n p ≤ K * |deriv (coord Q.S.f n) x| ∧
      |deriv (coord Q.S.f n) x| ≤ K * A.un n p ∧
      A.st n p ≤ K * |deriv (coord Q.S.g n) y| ∧
      |deriv (coord Q.S.g n) y| ≤ K * A.st n p := by
  obtain ⟨C,hC,hc⟩ := axes P
  have hp := zero_lt_one.trans_le hC
  refine ⟨(C : ℝ)^2,by positivity,?_⟩
  intro n Q x hx y hy p
  obtain ⟨hw,hW,_,_,ht⟩ := Q.track
  obtain ⟨hf,he⟩ := (ht x (Q.first.ge hx) y (Q.second hy)).2.2
  have ha := hc _ (hW 0 (Nat.zero_le _)) _ (Q.S.start hf)
  have hb := hc _ (hW n le_rfl) _ (hf.1 n le_rfl)
  have h₁ := first_lower hp.le hf ha.1 hb.1
  have h₂ := first_upper hp.le hf ha.1 hb.1
  have h₃ := second_derivative hp.le hf ha.2 hb.2
  rw [hw,he] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end Flows.Anosov.Scales
