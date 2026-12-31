module

public import Flows.Anosov.Equilibrium.AppendixCancellation
public import Flows.Anosov.Passages.TransverseFormula

/-! # Reading the transverse measure from a strip in strong coordinates -/

@[expose] public section
open scoped ENNReal
open Set MeasureTheory Real Metric
noncomputable section
namespace Flows.Anosov.Transverse
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    {A : Flow M} {μ : Measure M} {b : Chart M}
    {m ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] {r η : ℝ} {f : ℝ × ℝ → ℝ}

/-- Reading a density independent of time.
Use a strip of height r in the disk chart and subtract the strong unstable origin
from both endpoints of each fiber. -/
theorem read_density (R : Heights A b) (h : InBox μ b m)
    (hw : Weight (R.I ×ˢ R.J) η f) (he : 0 < η) (hr : 0 < r)
    (hz : (R.I ×ˢ R.J) ×ˢ Ioo 0 r ⊆ b.target)
    (hm : ∀ S : Set Coordinates, MeasurableSet S → MapsTo Prod.fst S (R.I ×ˢ R.J) →
      MapsTo (shiftHeight (Function.uncurry R.u)) S b.target →
      μ ((fun z : Coordinates => A.act z.2 (R.oU z.1.1 z.1.2)) '' S) =
        ∫⁻ z in S, ENNReal.ofReal (f z.1) ∂ν.prod volume) :
    m.restrict (R.I ×ˢ R.J) =
      (ν.restrict (R.I ×ˢ R.J)).withDensity (fun x => ENNReal.ofReal (f x)) := by
  let D := R.I ×ˢ R.J
  have hd : MeasurableSet D := R.first.measurableSet.prod R.second.measurableSet
  let ρ := (ν.restrict D).withDensity (fun x => ENNReal.ofReal (f x))
  obtain ⟨g,hg,hu⟩ := (measurable_origins R).1
  ext E hE
  let F := E ∩ D
  have hf : MeasurableSet F := hE.inter hd
  let S := {z : Coordinates | z.1 ∈ F ∧ z.2 + g z.1 ∈ Ioo 0 r}
  have hs : MeasurableSet S := (hf.preimage measurable_fst).inter
    (measurableSet_Ioo.preimage (measurable_snd.add (hg.comp measurable_fst)))
  have hl : MapsTo Prod.fst S D := fun _ hx => hx.1.2
  have ht : MapsTo (shiftHeight (Function.uncurry R.u)) S b.target := by
    intro z h'
    apply hz
    refine ⟨h'.1.2,?_⟩
    change z.2 + Function.uncurry R.u z.1 ∈ Ioo 0 r
    rw [← hu h'.1.2]
    exact h'.2
  have hh := ((h.strong R hs hl).1 ht).symm.trans (hm S hs hl ht)
  have hb : S ⊆ D ×ˢ (univ : Set ℝ) := fun _ hx => ⟨hl hx,mem_univ _⟩
  have hw' : (ρ.prod volume) S = ∫⁻ z in S, ENNReal.ofReal (f z.1) ∂ν.prod volume := by
    unfold ρ
    rw [prod_withDensity_left₀ (hw.integrable ν he hd).aemeasurable.ennreal_ofReal,
      Measure.restrict_prod_eq_prod_univ,← restrict_withDensity (hd.prod MeasurableSet.univ),
      Measure.restrict_apply hs,inter_eq_self_of_subset_left hb,withDensity_apply _ hs]
  have mass (ρ' : Measure (ℝ × ℝ)) : (ρ'.prod volume) S = ρ' F * ENNReal.ofReal r := by
    apply strip_mass _ hs hf
    · intro x hx
      refine ⟨-g x,?_⟩
      ext t
      simp only [S,mem_preimage,mem_ofPred_eq,mem_Ioo,hx,true_and]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    intro x hx
    ext t
    simp [S,hx]
  have hρ : ρ F = ρ E := by
    unfold ρ F
    rw [← restrict_withDensity hd,Measure.restrict_apply hf,Measure.restrict_apply hE,
      inter_assoc,inter_self]
  rw [← hw',mass,mass,hρ] at hh
  rw [Measure.restrict_apply hE]
  exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mp hh

end Flows.Anosov.Transverse
