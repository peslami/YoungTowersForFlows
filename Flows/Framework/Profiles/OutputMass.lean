module

public import Flows.Framework.Profiles.ObservationSeries

/-! # Mass of each smoothed output -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section

/-- Integral of a height average.
For each fixed translation the absolute height integral is unchanged.
Use this bound to exchange height and translation. -/
theorem tent_mass {f : ℝ → ℝ} (hm : Measurable f) (hf : Integrable f) (hr : 0 < r) :
    (∫ s, tentAverage r f s) = ∫ s, f s := by
  let G := fun p : ℝ × ℝ => tent r p.2 * f (p.1-p.2)
  have hg : Measurable G := ((continuous_tent r).measurable.comp measurable_snd).mul
    (hm.comp (measurable_fst.sub measurable_snd))
  have hi (v : ℝ) : Integrable (fun s => G (s,v)) :=
    ((measurePreserving_sub_right volume v).integrable_comp_of_integrable hf).const_mul (tent r v)
  have hn (v : ℝ) : (∫ s, ‖G (s,v)‖) = tent r v * ∫ s, ‖f s‖ := by
    simp only [G,norm_mul,Real.norm_of_nonneg (tent_nonneg _ _),integral_const_mul]
    rw [integral_sub_right_eq_self (fun s => ‖f s‖)]
  have hj : Integrable G (volume.prod volume) := by
    apply (integrable_prod_iff' hg.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hi,?_⟩
    simp_rw [hn]
    exact (tent_integrable r).mul_const _
  simp_rw [tent_translations]
  change (∫ s, ∫ v, G (s,v)) = _
  rw [← integral_prod G hj, integral_prod_symm G hj]
  simp only [G,integral_const_mul,integral_sub_right_eq_self f,
    integral_mul_const,tent_area hr,one_mul]

namespace Profile

/-- Preservation of profile mass.
The identity holds separately at every future. -/
theorem average_mass (u : Profile X Y) (ν : Measure X) (hr : 0 < r) :
    (u.average r hr).mass ν = u.mass ν := by
  obtain ⟨R,K,hR,hK,hs,hu⟩ := u.bounded
  apply integral_congr_ae
  exact Eventually.of_forall fun x =>
    tent_mass (u.slice x) ((hu x).integral (u.slice x) hK hR (hs x)).1 hr

/-- Output mass. At positive indices
the two translates of the average have equal integrals. -/
theorem output_mass (u : Profile X Y) (ν : Measure X) (Q : ℝ) (i : ℕ) :
    (u.output Q i).mass ν = if i = 0 then u.mass ν else 0 := by
  by_cases hi : i = 0
  · simp only [output,hi,ite_true,average_mass]
  rw [ite_eq_right hi,mass]
  have hr : 0 < dyadicWidth Q i := by unfold dyadicWidth; positivity
  let w := u.average (dyadicWidth Q i) hr
  obtain ⟨R,K,hR,hK,hs,hu⟩ := w.bounded
  have he (x : X) : (∫ s, (u.output Q i).value x s) = 0 := by
    have hm := ((hu x).integral (w.slice x) hK hR (hs x)).1
    have ht : Integrable (fun s => w.value x (s-dyadicWidth Q i)) :=
      (measurePreserving_sub_right volume _).integrable_comp_of_integrable hm
    simp only [output_eq,heightOutput,ite_eq_right hi]
    change (∫ s, w.value x s - w.value x (s-dyadicWidth Q i)) = _
    rw [integral_sub hm ht,integral_sub_right_eq_self,sub_self]
  simp only [he,integral_zero]

end Profile
end
end Flows.Framework
