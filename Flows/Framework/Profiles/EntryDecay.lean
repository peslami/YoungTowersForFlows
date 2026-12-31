module

public import Flows.Framework.Profiles.WindowPairing

/-! # Exponential accuracy of the change to stable heights -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}

/-- Decay for a single change of past.
Cover the support by consecutive units starting at the negative
support radius. Taking square roots halves the contraction rate. -/
theorem past_error_decay (ht : T.ExponentialTail) (hr : 1 ≤ R) (hk : 0 < K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ u : Profile X Y,
      (∀ x s, R ≤ |s| → u.value x s = 0) → (∀ x, HeightBound (u.value x) K) →
      ∀ g, UnitLip g → ∀ t : ℝ, |V.pastError u t g| ≤ C*Real.exp (-c*t) := by
  obtain ⟨c,D,hc,hD,he⟩ := V.window_decay ht
  obtain ⟨n,hn⟩ := exists_nat_gt (2*R)
  have hn' : 0 < (n : ℝ) := by linarith
  let B := K^2*(n*D)*Real.exp (c*R)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨Real.sqrt B,c/2,Real.sqrt_pos.mpr hB,half_pos hc,fun u hs hu g hg t => ?_⟩
  obtain ⟨hi,hb⟩ := he g hg u.past t (-R) n
  have hw (x s) (h : s ∉ Ico (-R) (-R+n)) : u.value x s = 0 := by
    apply hs
    by_contra! ha
    obtain ⟨hl,hr'⟩ := abs_lt.mp ha
    exact h ⟨hl.le,by linarith⟩
  have hf := (V.past_square hg t n hw hu hi).trans
    (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hB.le,sq (Real.exp _),← Real.exp_add]
  refine hf.trans_eq ?_
  unfold B
  rw [mul_assoc (K^2*(n*D)),← Real.exp_add]
  ring_nf

/-- Observation estimate on entry.
The same constants work for all unit amplitudes and indices.
At index zero the reference error is multiplied by the input
mass, whose absolute value is at most two. -/
theorem entry_decay (ht : T.ExponentialTail) (w : Profile X Y) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ Q : ℝ, 0 ≤ Q → ∀ γ : ℝ, ∀ u : Profile X Y,
      u.Amplitude γ 1 → ∀ j : ℕ, ∀ g, UnitLip g → ∀ t : ℝ,
        |u.centered w ψ T.u T.ν Q j t g - V.stableObservation (T.entry u w Q j) t g| ≤
          C*Real.exp (-c*t) := by
  let _ := T.phase_borel
  obtain ⟨R,K,hr,hk,hs⟩ := T.entry_components w
  obtain ⟨C,c,hC,hc,he⟩ := V.past_error_decay ht hr hk
  refine ⟨3*C,c,by positivity,hc,fun Q hq γ u hu j g hg t => ?_⟩
  obtain ⟨hw,hv,h⟩ := hs Q hq
  obtain ⟨hf,hb⟩ := h γ u hu j
  have hi := he _ hf hb g hg t
  have hj := he _ hw hv g hg t
  have hm := hu.mass_le_two ψ T.unstable_origin T.mass
  have hl (z : M) : |g z| ≤ 1 := by simpa using hg.control.bound z
  rw [V.entry_error u w Q j t (hg.control.continuous zero_lt_one).measurable hl]
  split
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hh := mul_le_mul hm hj (abs_nonneg _) (by norm_num)
    linarith
  rw [sub_zero]
  linarith [show 0 < C*Real.exp (-c*t) by positivity]

end
end Flows.Framework.YoungStructure.Realization
