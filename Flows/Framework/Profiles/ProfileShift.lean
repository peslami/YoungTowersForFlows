module

public import Flows.Framework.Plaques.HeightEstimates

/-! # Translating profiles in the height coordinate -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section

/-- Increasing a norm bound.
The squared integral is unchanged. -/
theorem HeightBound.mono {v : ℝ → ℝ} (hv : HeightBound v A) (h : A ≤ B) :
    HeightBound v B := ⟨hv.1.trans h,hv.2.1,hv.2.2.trans (pow_le_pow_left₀ hv.1 h 2)⟩

/-- Measurable slice. Hold the future fixed. -/
theorem Profile.slice (u : Profile X Y) (x : X) : Measurable (u.value x) :=
  u.measurable.comp (measurable_const.prodMk measurable_id)

/-- Support after translation.
The radius increases by at most the absolute translation. -/
theorem Profile.shift_support (h : ∀ x s, R ≤ |s| → u.value x s = 0)
    (v : ℝ) (x : X) (s : ℝ) (hs : R+|v| ≤ |s|) : u.value x (s-v) = 0 := by
  apply h
  have ht := abs_add_le (s-v) v
  rw [sub_add_cancel] at ht
  linarith

/-- Height translation.
A positive translation moves the support toward positive heights. -/
def Profile.shift (u : Profile X Y) (v : ℝ) : Profile X Y where
  past := u.past
  value x s := u.value x (s-v)
  measurable := u.measurable.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))
  bounded := by
    obtain ⟨R,K,hr,hk,hs,hu⟩ := u.bounded
    exact ⟨R+|v|,K,hr.trans (le_add_of_nonneg_right (abs_nonneg _)),hk,
      Profile.shift_support hs v,fun x => (hu x).translated (a := v) (Eventually.of_forall fun _ => rfl)⟩

variable [MeasurableSpace M]

/-- Observation after translation.
Translating a profile adds the same time to its observation. -/
theorem Profile.observe_shift (u : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M)
    (ν : Measure X) (v t : ℝ) (g : M → ℝ) :
    (u.shift v).observe ψ o ν t g = u.observe ψ o ν (t+v) g := by
  unfold observe
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← integral_sub_right_eq_self (fun s => u.value x s *
    g (ψ.act (t+v+s) (o (x,u.past)))) v]
  simp only [shift,show ∀ s : ℝ, t+v+(s-v) = t+s by intro s; ring]

/-- For Definition 5.1. Mass after translation. Lebesgue measure is invariant. -/
theorem Profile.mass_shift (u : Profile X Y) (ν : Measure X) (v : ℝ) :
    (u.shift v).mass ν = u.mass ν := by
  unfold mass
  exact integral_congr_ae (Eventually.of_forall fun x => integral_sub_right_eq_self (u.value x) v)

end
end Flows.Framework
