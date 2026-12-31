module

public import Flows.Framework.Profiles.EntryMass

/-! # Uniform support and height bounds on entry -/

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

/-- Output in stable heights.
The change of origin enlarges the support radius by the shift
bound and preserves the height norm. -/
theorem stable_output_bounds (hs : ∀ x s, R ≤ |s| → u.value x s = 0)
    (hu : ∀ x, HeightBound (u.value x) K) (hL : ∀ x y, |T.B.shift x y| ≤ L)
    (hq : 0 ≤ Q) (j : ℕ) :
    (∀ x s, R+2+L ≤ |s| → (T.atStable (u.output Q j)).value x s = 0) ∧
    ∀ x, HeightBound ((T.atStable (u.output Q j)).value x) (4*K) := by
  obtain ⟨ht,hv⟩ := Profile.output_bounds hs hu hq j
  refine ⟨stable_support ht hL,fun x => ?_⟩
  apply (hv x).translated (a := -T.B.shift x (u.output Q j).past)
  exact Eventually.of_forall fun s => by rw [sub_neg_eq_add]; rfl

/-- Common bounds for the two translated outputs.
Fix the reference before choosing the constants. The first
profile varies over all unit amplitudes. -/
theorem entry_components (T : YoungStructure ψ X Y ι) (w : Profile X Y) :
    ∃ R K : ℝ, 1 ≤ R ∧ 0 < K ∧ ∀ Q : ℝ, 0 ≤ Q →
      (∀ x s, R ≤ |s| → (T.atStable (w.output Q 0)).value x s = 0) ∧
      (∀ x, HeightBound ((T.atStable (w.output Q 0)).value x) K) ∧
      ∀ γ : ℝ, ∀ u : Profile X Y, u.Amplitude γ 1 → ∀ j : ℕ,
        (∀ x s, R ≤ |s| → (T.atStable (u.output Q j)).value x s = 0) ∧
        ∀ x, HeightBound ((T.atStable (u.output Q j)).value x) K := by
  obtain ⟨L,hL⟩ := T.bounded
  obtain ⟨R,K,hr,hk,hs,hw⟩ := w.bounded
  have hl (x y) := (hL x y).trans (le_abs_self L)
  refine ⟨R+2+|L|,4*(K+1),by linarith [abs_nonneg L],by positivity,fun Q hq => ?_⟩
  obtain ⟨ht,hh⟩ := stable_output_bounds hs (fun x => (hw x).mono
    (show K ≤ K+1 by linarith)) hl hq 0
  refine ⟨ht,hh,fun γ u hu j => ?_⟩
  obtain ⟨hu,A,B,_,hb,ha,hf,_⟩ := hu
  exact stable_output_bounds (u := u) (fun x s h => hu x s (hr.trans h))
    (fun x => (hf x).mono (by linarith)) hl hq j

/-- Uniform bounds for the centered entry.
The absolute mass of a unit amplitude is at most two. -/
theorem entry_bounds (T : YoungStructure ψ X Y ι) (w : Profile X Y) :
    ∃ R K : ℝ, 1 ≤ R ∧ 0 < K ∧ ∀ Q : ℝ, 0 ≤ Q → ∀ γ : ℝ, ∀ u : Profile X Y,
      u.Amplitude γ 1 → ∀ j : ℕ, (∀ x s, R ≤ |s| → T.entry u w Q j x s = 0) ∧
        ∀ x, HeightBound (T.entry u w Q j x) K := by
  obtain ⟨R,K,hr,hk,h⟩ := T.entry_components w
  refine ⟨R,6*K,hr,by positivity,fun Q hq γ u hu j => ?_⟩
  obtain ⟨hs,hf,he⟩ := h Q hq
  obtain ⟨ht,hg⟩ := he γ u hu j
  refine ⟨fun x s hx => by simp [entry,ht x s hx,hs x s hx],fun x => ?_⟩
  unfold entry
  by_cases hj : j = 0
  · subst j
    have hm := hu.mass_le_two ψ T.unstable_origin T.mass
    have hh := (hf x).scale (a := -u.mass T.ν) (L := 2*K)
      (by rw [abs_neg]; exact mul_le_mul_of_nonneg_right hm hk.le)
    have hi := (hg x).add_bound hh ((T.atStable (u.output Q 0)).slice x)
      (measurable_const.mul ((T.atStable (w.output Q 0)).slice x)) (by linarith : 2*(K+2*K) ≤ 6*K)
    simpa only [ite_true,neg_mul,sub_eq_add_neg] using hi
  simpa only [ite_eq_right hj,sub_zero] using (hg x).mono (by linarith : K ≤ 6*K)

end
end Flows.Framework.YoungStructure
