module

public import Flows.Framework.Decay.LocalWindow
public import Flows.Framework.Plaques.CenteredReduction

/-! # Centered decay from the one-step estimate -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology

variable [MeasurableSpace Y] [MeasurableSpace M] {ψ : BorelFlow M} {o : X × Y → M}
    {ν : Measure X} {g : M → ℝ}
variable [MetricSpace X] [MetricSpace M] [BorelSpace M] {w : Profile X Y}
    {C c ξ t : ℝ}
open WindowIteration
/-- Admissible scale.
The starting width must be dyadic and the scale at least two. -/
def AdmissibleScale (Q : ℝ) : Prop := 2 ≤ Q ∧ ∃ n : ℕ, Q = n*Real.log 2

/-- Arbitrarily large admissible scales.
Round the required lower bound up in units of the logarithm of two. -/
theorem admissible_above (r : ℝ) : ∃ Q, AdmissibleScale Q ∧ r ≤ Q := by
  let n := ⌈max 2 r / Real.log 2⌉₊
  have h : max 2 r ≤ n*Real.log 2 :=
    (div_le_iff₀ (by positivity : 0 < Real.log 2)).mp (Nat.le_ceil _)
  exact ⟨_,⟨(le_max_left _ _).trans h,n,rfl⟩,(le_max_right _ _).trans h⟩

/-- Dyadic widths.
The same integer offset applies to all window indices. -/
theorem AdmissibleScale.width (h : AdmissibleScale Q) :
    ∃ n : ℕ, ∀ j, dyadicWidth Q j = (2:ℝ)⁻¹ ^ (j+n) := by
  obtain ⟨_,n,rfl⟩ := h
  exact ⟨n,fun j => by
    rw [dyadicWidth,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),
      pow_add,inv_pow,inv_pow]⟩

namespace Profile

/-- Uniform one-step hypothesis.
Take the zero-index scale equal to the initial scale. The
replacement delay can depend on the scale. The coefficients
and the two decay exponents must be independent of it. -/
def UniformStep (w : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M) (ν : Measure X)
    (γ : ℝ) : Prop :=
  ∃ C a b Q₀ : ℝ, 0 < C ∧ 0 < a ∧ 0 < b ∧
    ∀ Q ≥ Q₀, AdmissibleScale Q → ∃ D : ℝ, 0 ≤ D ∧ w.WindowStep ψ o ν γ Q C a b D

/-- Theorem 9.1 for unit tests from Lemma 9.2.
One sufficiently large scale works for every sufficiently small
positive index exponent. The rate can depend on that exponent. -/
theorem UniformStep.decay (h : w.UniformStep ψ o ν γ) (ho : Measurable o)
    (hn : ν univ = 1) :
    ∃ ε Q : ℝ, 0 < ε ∧ AdmissibleScale Q ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ε →
      ∃ A c : ℝ, CenteredEstimate w ψ o ν γ ξ Q A c := by
  obtain ⟨C,a,b,Q₀,hp,ha,hb,hs⟩ := h
  obtain ⟨Q₁,hq,hc⟩ := choose_scale hp ha
  obtain ⟨Q,had,hmax⟩ := admissible_above (max Q₀ Q₁)
  have h₁ := (le_max_right _ _).trans hmax
  have hQ : 0 ≤ Q := hq.trans h₁
  obtain ⟨D,hd,he⟩ := hs Q ((le_max_left _ _).trans hmax) had
  obtain ⟨B,hB,hu⟩ := w.centered_bound ψ ho hn
  have hf (j t) (z : WindowData X Y M γ) : |w.windows ψ o ν γ Q j t z| ≤ B := by
    have hg := z.property.2.control
    have hl := hu Q hQ j _ γ z.property.1 t 1 _ (hg.continuous one_pos).measurable
      (fun x => by simpa only [Real.norm_eq_abs] using hg.bound x)
    rwa [abs_one,mul_one] at hl
  refine ⟨a/2/Real.log 2,Q,by positivity,had,fun ξ hx hx' => ?_⟩
  obtain ⟨L,c,hL⟩ := choose_rate hp ha hb hx ((le_div_iff₀ (by positivity)).mp hx')
    hQ hd (hc Q h₁ D) Q
  obtain ⟨A,hA,hw⟩ := hL.decay hB hf (he.recurrence hp hd)
  exact ⟨A,c,hQ,hA,hL.rate,fun j u ha g hg t _ => hw j t ⟨(u,g),ha,hg⟩⟩

end Profile

omit [MeasurableSpace Y] [BorelSpace M] in
/-- Lipschitz tests of arbitrary size.
Normalize by twice the common bound for the absolute value
and Lipschitz constant. The zero bound is handled separately. -/
theorem CenteredEstimate.lipschitz (h : CenteredEstimate w ψ o ν γ ξ Q C c)
    (i : ℕ) (hu : u.Amplitude γ 1) (hg : HolderControl g 1 L) (ht : 0 ≤ t) :
    |u.centered w ψ o ν Q i t g| ≤ 2*C*2^(ξ*i)*Real.exp (-c*t)*L := by
  rcases hg.nonneg.eq_or_lt with hl|hl
  · have he : g = fun _ => 0 := funext fun x => norm_le_zero_iff.mp (hl ▸ hg.bound x)
    simp [he,← hl,Profile.centered,Profile.observe]
  have he := h.bound i u hu _ (hg.unit hl) t ht
  have hd (v : Profile X Y) :
      v.observe ψ o ν t (fun x => g x / (2*L)) = v.observe ψ o ν t g / (2*L) := by
    simp only [Profile.observe,← mul_div_assoc,integral_div]
  have eq : u.centered w ψ o ν Q i t (fun x => g x / (2*L)) =
      u.centered w ψ o ν Q i t g / (2*L) := by
    unfold Profile.centered
    rw [hd,hd]
    split <;> ring
  rw [eq,abs_div,abs_of_pos (by positivity : 0 < 2*L),div_le_iff₀ (by positivity)] at he
  exact he.trans_eq (by ring)

variable {ι : Type*} [MeasurableSpace ι] [MetricSpace Y] {S : YoungStructure ψ X Y ι}

omit [BorelSpace M] in
/-- Centered decay input for plaque estimates.
Use the same reference for every admissible amplitude exponent. -/
theorem YoungStructure.centered_of_step (hw : w.Reference)
    (hs : ∀ γ : ℝ, 0 < γ → γ < S.ζ/2 → w.UniformStep ψ S.u S.ν γ) :
    S.CenteredDecay := by
  let _ := S.phase_borel
  refine ⟨w,hw,fun γ hg hg' ε he => ?_⟩
  obtain ⟨δ,Q,hd,_,hq⟩ := (hs γ hg hg').decay S.unstable_origin S.mass
  have hx : 0 < min δ ε := lt_min hd he
  obtain ⟨A,c,h⟩ := hq _ hx (min_le_left _ _)
  exact ⟨_,Q,A,c,hx,min_le_right _ _,h⟩

end
end Flows.Framework
