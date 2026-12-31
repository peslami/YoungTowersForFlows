module

public import Flows.Framework.Profiles.StablePointwise

/-! # Pointwise estimates for the centered entry -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}

open Past Tower
open scoped ENNReal
noncomputable section
open Function
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}

omit [MeasurableSpace X] in
/-- Pointwise bounds after centering.
The absolute mass of the input is at most two, so three times
the common bound suffices for each estimate. -/
theorem PointwiseRegular.subtract {p h : X → ℝ → ℝ}
    (hp : PointwiseRegular p γ K) (hh : PointwiseRegular h γ K) (hc : |c| ≤ 2) :
    PointwiseRegular (fun x s => p x s - c*h x s) γ (3*K) := by
  have he {a b L : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ L) : |a-c*b| ≤ 3*L := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul hc hb (abs_nonneg b) (by norm_num)]
  refine ⟨fun x => (hp.1 x).sub ((hh.1 x).const_mul c),
    fun x s => he (hp.2.1 x s) (hh.2.1 x s),?_,?_⟩
  · intro x s
    have hd : deriv (fun t => p x t - c*h x t) s = deriv (p x) s - c*deriv (h x) s :=
      ((hp.1 x s).hasDerivAt.sub ((hh.1 x s).hasDerivAt.const_mul c)).deriv
    rw [hd]
    exact he (hp.2.2.1 x s) (hh.2.2.1 x s)
  intro x z s
  rw [show p x s - c*h x s - (p z s - c*h z s) =
    p x s - p z s - c*(h x s - h z s) by ring,mul_assoc]
  exact he (hp.2.2.2 x z s) (hh.2.2.2 x z s)

/-- Inverse square bound.
For each fixed reference the coefficient is uniform over all
widths, amplitudes and admissible exponents. -/
theorem entry_pointwise (T : YoungStructure ψ X Y ι) (hw : w.Reference) :
    ∃ B : ℝ, 0 < B ∧ ∀ γ : ℝ, 0 < γ → γ ≤ T.ζ → ∀ u : Profile X Y,
      u.Amplitude γ 1 → ∀ Q : ℝ, 0 ≤ Q → ∀ j : ℕ,
        PointwiseRegular (T.entry u w Q j) γ (B/(dyadicWidth Q j)^2) := by
  obtain ⟨K,hk,hw',he⟩ := entry_input_bounds hw
  have hp : 0 < K := by linarith
  have hc : 0 < T.C := by linarith [T.constant]
  refine ⟨12*K*(1+T.C),by positivity,fun γ hg hg' u hu Q hq j => ?_⟩
  obtain ⟨hd,h⟩ := he γ
  obtain ⟨hi,hf⟩ := h u hu
  have hj := T.stable_output_pointwise hg hg' hp hi hf hq j
  rw [show 12*K*(1+T.C)/(dyadicWidth Q j)^2 =
    3*(4/(dyadicWidth Q j)^2*K*(1+T.C)) by ring]
  by_cases hz : j = 0
  · subst j
    exact hj.subtract (T.stable_output_pointwise hg hg' hp hw' hd hq 0)
      (hu.mass_le_two ψ T.unstable_origin T.mass)
  have ht := hj.subtract hj (c := 0) (by norm_num)
  unfold entry
  simpa only [ite_eq_right hz,zero_mul,sub_zero] using ht

/-- For Lemma 5.5. Pointwise estimate at the dyadic width.
Allow three independent evaluation heights for the value,
derivative and future difference. This bounds the sum of
the three suprema with a single constant and exponent. -/
theorem entry_pointwise_sum (T : YoungStructure ψ X Y ι) (hw : w.Reference) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ T.ζ → ∀ u : Profile X Y,
      u.Amplitude γ 1 → ∀ Q : ℝ, 0 ≤ Q → ∀ j : ℕ, ∀ x z p q : X, ∀ s t v : ℝ,
        |T.entry u w Q j x s| + |deriv (T.entry u w Q j z) t| +
        |T.entry u w Q j p v - T.entry u w Q j q v| / dist p q ^ γ ≤
          C*(dyadicWidth Q j) ^ (-C) := by
  obtain ⟨B,hB,h⟩ := T.entry_pointwise hw
  let C := 3*B+2
  refine ⟨C,by unfold C; positivity,fun γ hg hg' u hu Q hq j x z p q s t v => ?_⟩
  obtain ⟨_,hf,hd,he⟩ := h γ hg hg' u hu Q hq j
  obtain ⟨hr,hl,hl'⟩ := width_bounds hq j
  let r := dyadicWidth Q j
  have hh : |T.entry u w Q j p v - T.entry u w Q j q v| / dist p q ^ γ ≤ B/r^2 := by
    by_cases hp : p = q
    · subst q
      rw [sub_self,abs_zero,zero_div]
      positivity
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hp) γ)).mpr (he p q v)
  refine (add_le_add (add_le_add (hf x s) (hd z t)) hh).trans ?_
  have hpow := Real.rpow_le_rpow_of_exponent_ge hr (hl.trans hl')
    (show -C ≤ -(2 : ℝ) by unfold C; linarith)
  refine le_trans ?_ (mul_le_mul (show 3*B ≤ C by unfold C; linarith) hpow
    (by positivity) (by unfold C; positivity))
  rw [Real.rpow_neg hr.le,Real.rpow_two]
  unfold r
  exact le_of_eq (by ring)

end
end Flows.Framework.YoungStructure
