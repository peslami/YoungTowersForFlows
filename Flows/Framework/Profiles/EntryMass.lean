module

public import Flows.Framework.Profiles.StableEntry

/-! # Product integrals of stable entry profiles -/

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

omit [MetricSpace X] [MetricSpace Y] [MeasurableSpace Y] in
/-- Product integrability.
A common height norm and bounded support control the integral of
the absolute value uniformly in the future variable. -/
theorem profile_integrable {ν : Measure X} (hn : ν univ = 1) (u : Profile X Y) :
    Integrable (uncurry u.value) (ν.prod volume) := by
  let _ : IsFiniteMeasure ν := ⟨by rw [hn]; exact ENNReal.one_lt_top⟩
  obtain ⟨R,K,hr,hk,hs,hb⟩ := u.bounded
  have he (x) := (hb x).integral (u.slice x) hk hr (hs x)
  refine (integrable_prod_iff u.measurable.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun x => (he x).1,(integrable_const ((1+2*R)*K)).mono'
      u.measurable.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [uncurry,Real.norm_eq_abs] using (he x).2

/-- Product mass after changing origins.
Translate the height integral at each fixed future. -/
theorem mass_atStable (T : YoungStructure ψ X Y ι) (u : Profile X Y) :
    (∫ p, uncurry (T.atStable u).value p ∂T.ν.prod volume) = u.mass T.ν := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  rw [integral_prod _ (profile_integrable T.mass _)]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    integral_add_right_eq_self (u.value x) (T.B.shift x u.past))

/-- Integrability of the centered entry.
The reference contribution uses a constant coefficient. -/
theorem entry_integrable (T : YoungStructure ψ X Y ι) (u w : Profile X Y) (Q : ℝ) (j : ℕ) :
    Integrable (uncurry (T.entry u w Q j)) (T.ν.prod volume) := by
  have hi := profile_integrable T.mass (T.atStable (u.output Q j))
  have hj := profile_integrable T.mass (T.atStable (w.output Q 0))
  by_cases h : j = 0
  · subst j
    exact hi.sub (hj.const_mul (u.mass T.ν))
  unfold uncurry entry
  simp only [ite_eq_right h,sub_zero]
  exact hi

/-- Zero product integral.
Positive outputs have zero mass. At index zero the reference
has mass one and removes exactly the original mass. -/
theorem entry_mass (T : YoungStructure ψ X Y ι) (u : Profile X Y)
    (hw : w.Reference) (Q : ℝ) (j : ℕ) :
    (∫ p, uncurry (T.entry u w Q j) p ∂T.ν.prod volume) = 0 := by
  by_cases h : j = 0
  · subst j
    change (∫ p, uncurry (T.atStable (u.output Q 0)).value p -
      u.mass T.ν * uncurry (T.atStable (w.output Q 0)).value p ∂T.ν.prod volume) = 0
    rw [integral_sub (profile_integrable T.mass _)
      ((profile_integrable T.mass _).const_mul _),integral_const_mul,
      T.mass_atStable,T.mass_atStable,Profile.output_mass,Profile.output_mass,hw.mass T.mass]
    simp
  have he : T.entry u w Q j = (T.atStable (u.output Q j)).value := by
    funext x s
    simp [entry,h]
  rw [he,T.mass_atStable,Profile.output_mass,ite_eq_right h]

end
end Flows.Framework.YoungStructure
