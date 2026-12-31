module

public import Flows.Framework.Replacement.StableReplacement

/-! # Entry into stable heights -/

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

/-- Support under a bounded change of origin.
The absolute height can decrease by at most the shift bound. -/
theorem stable_support (hs : ∀ x s, R ≤ |s| → u.value x s = 0)
    (hL : ∀ x y, |T.B.shift x y| ≤ L) (x : X) (s : ℝ) (h : R+L ≤ |s|) :
    u.value x (s+T.B.shift x u.past) = 0 := by
  apply hs
  have he := abs_sub (s+T.B.shift x u.past) (T.B.shift x u.past)
  rw [add_sub_cancel_right] at he
  linarith [hL x u.past]

/-- Profile in stable heights.
At stable height s the unstable height is s plus the shift.
Retain the original past for evaluating the observation. -/
def atStable (T : YoungStructure ψ X Y ι) (u : Profile X Y) : Profile X Y where
  past := u.past
  value x s := u.value x (s+T.B.shift x u.past)
  measurable := u.measurable.comp (measurable_fst.prodMk
    (measurable_snd.add (T.shift.comp (measurable_fst.prodMk measurable_const))))
  bounded := by
    obtain ⟨R,K,hr,hk,hs,hu⟩ := u.bounded
    obtain ⟨L,hL⟩ := T.bounded
    refine ⟨R+|L|,K,by linarith [abs_nonneg L],hk,
      stable_support hs (fun x y => (hL x y).trans (le_abs_self L)),fun x => ?_⟩
    apply (hu x).translated (a := -T.B.shift x u.past)
    exact Eventually.of_forall fun s => by rw [sub_neg_eq_add]

/-- Observation on the original plaque.
The positive height shift cancels the change of flow origin. -/
theorem observe_atStable (T : YoungStructure ψ X Y ι) (u : Profile X Y) (t : ℝ) (g : M → ℝ) :
    (T.atStable u).observe ψ T.b T.ν t g = u.observe ψ T.u T.ν t g := by
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [atStable,T.origin,← ψ.add,add_assoc]
  exact integral_add_right_eq_self
    (fun s => u.value x s * g (ψ.act (t+s) (T.u (x,u.past)))) (T.B.shift x u.past)

/-- For Lemma 5.5. Centered entry profile.
At index zero shift each output using its own past before subtraction. -/
def entry (T : YoungStructure ψ X Y ι) (u w : Profile X Y) (Q : ℝ) (j : ℕ)
    (x : X) (s : ℝ) :=
  (T.atStable (u.output Q j)).value x s -
    if j = 0 then u.mass T.ν * (T.atStable (w.output Q 0)).value x s else 0

/-- Measurability of entry.
Each translated output is jointly measurable. -/
theorem measurable_entry (T : YoungStructure ψ X Y ι) (u w : Profile X Y) (Q : ℝ) (j : ℕ) :
    Measurable (uncurry (T.entry u w Q j)) := by
  by_cases h : j = 0
  · exact (T.atStable (u.output Q j)).measurable.sub (by
      simp only [h,ite_true]
      exact measurable_const.mul (T.atStable (w.output Q 0)).measurable)
  unfold uncurry entry
  simp only [ite_eq_right h,sub_zero]
  exact (T.atStable (u.output Q j)).measurable

end
end Flows.Framework.YoungStructure
