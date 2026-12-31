module

public import Flows.Framework.Profiles.StableOutput

/-! # Height and future regularity of centered stable profiles -/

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
/-- Subtracting the reference.
When the mass coefficient has absolute value at most two, the
difference satisfies both estimates with four times the bound. -/
theorem EntryRegular.subtract {p h : X → ℝ → ℝ}
    (hp : EntryRegular p γ K) (hh : EntryRegular h γ K) (hc : |c| ≤ 2) :
    EntryRegular (fun x s => p x s - c*h x s) γ (4*K) := by
  have he {f g : ℝ → ℝ} {L : ℝ} (hf : HeightBound f L) (hg : HeightBound g L)
      (hm : Measurable f) (hn : Measurable g) :
      HeightBound (fun s => f s - c*g s) (4*L) := by
    have h₁ := hf.mono (show L ≤ 2*L by linarith [hf.1])
    have h₂ := hg.scale (mul_le_mul_of_nonneg_right hc hg.1)
    rw [show 4*L = 2*(2*L) by ring]
    exact h₁.difference h₂ hm (measurable_const.mul hn)
  refine ⟨fun x => (hp.1 x).sub ((hh.1 x).const_mul c),fun x => ?_,fun x z => ?_⟩
  · have hd : deriv (fun s => p x s - c*h x s) = fun s => deriv (p x) s - c*deriv (h x) s := by
      funext s
      exact (((hp.1 x s).hasDerivAt).sub ((hh.1 x s).hasDerivAt.const_mul c)).deriv
    rw [hd]
    exact he (hp.2.1 x) (hh.2.1 x) (measurable_deriv _) (measurable_deriv _)
  have hu := he (hp.2.2 x z) (hh.2.2 x z)
    ((hp.1 x).continuous.measurable.sub (hp.1 z).continuous.measurable)
    ((hh.1 x).continuous.measurable.sub (hh.1 z).continuous.measurable)
  rw [mul_assoc]
  convert hu using 1
  funext s
  ring

omit [MetricSpace Y] [MeasurableSpace Y] in
/-- Uniform future estimates for both inputs.
The smooth reference is constant in the future, so it satisfies
the same Hölder bound for every positive exponent. -/
theorem entry_input_bounds (hw : w.Reference) :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ x, HeightBound (w.value x) K) ∧
      ∀ γ : ℝ, (∀ x z, HeightBound (fun s => w.value x s - w.value z s) (K*dist x z ^ γ)) ∧
      ∀ u : Profile X Y, u.Amplitude γ 1 → (∀ x, HeightBound (u.value x) K) ∧
        ∀ x z, HeightBound (fun s => u.value x s - u.value z s) (K*dist x z ^ γ) := by
  obtain ⟨_,K,_,hk,_,hh⟩ := w.bounded
  obtain ⟨f,hf,_⟩ := hw
  refine ⟨K+1,by linarith,fun x => (hh x).mono (by linarith),fun γ => ⟨?_,?_⟩⟩
  · intro x z
    rw [hf x,hf z]
    simp [HeightBound,show 0 ≤ (K+1)*dist x z ^ γ by positivity]
  intro u hu
  refine ⟨fun x => (hu.height x).mono (by linarith),?_⟩
  obtain ⟨_,A,B,ha,_,hb,_,hd⟩ := hu
  exact fun x z => (hd x z).mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Regularity at the entry scale.
Use one constant for all the outputs, including the reference
correction, which occurs only at index zero. -/
theorem entry_regular (T : YoungStructure ψ X Y ι) (hw : w.Reference) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ T.ζ → ∀ u : Profile X Y,
      u.Amplitude γ 1 → ∀ Q : ℝ, 0 ≤ Q → ∀ j : ℕ,
        EntryRegular (T.entry u w Q j) γ (C/dyadicWidth Q j) := by
  obtain ⟨K,hk,hw',he⟩ := entry_input_bounds hw
  have hp : 0 < K := by linarith
  have hc : 0 < T.C := by linarith [T.constant]
  refine ⟨4*((4+8*T.C)*K),by positivity,fun γ hg hg' u hu Q hq j => ?_⟩
  obtain ⟨hd,h⟩ := he γ
  obtain ⟨hi,hf⟩ := h u hu
  have hj := T.stable_output_regular hg hg' hp hi hf hq j
  rw [mul_div_assoc]
  by_cases hz : j = 0
  · subst j
    exact hj.subtract (T.stable_output_regular hg hg' hp hw' hd hq 0)
      (hu.mass_le_two ψ T.unstable_origin T.mass)
  have ht := hj.subtract hj (c := 0) (by norm_num)
  unfold entry
  simpa only [ite_eq_right hz,zero_mul,sub_zero] using ht

end
end Flows.Framework.YoungStructure
