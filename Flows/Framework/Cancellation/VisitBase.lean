module

public import Flows.Framework.Cancellation.IterateWidth

/-! # The weighted base measure and the inverse return -/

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
open ProbabilityTheory

variable {Z : Set X} {d : X → ℝ≥0∞}

/-- Weighted base measure.
The density depends only on the future coordinate. -/
def weightedBase (d : X → ℝ≥0∞) :=
  V.E.m.withDensity (fun p => d p.1)

/-- Total mass.
Integrate the density against the future marginal. -/
theorem weightedBase_mass (hd : Measurable d) :
    V.weightedBase d univ = ∫⁻ x, d x ∂T.ν := by
  rw [weightedBase,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have he := lintegral_map (μ := V.E.m) hd measurable_fst
  rw [show V.E.m.map Prod.fst = T.ν from V.E.marginal] at he
  exact he.symm

/-- Uniform mass of the visit measures.
The bound holds over the full interval of visit parameters. -/
theorem weightedBase_visit (H : Visits.Family T.F Z T.ν) {d : X → ℝ≥0∞}
    (hd : d ∈ H.densities) :
    IsFiniteMeasure (V.weightedBase d) ∧ (V.weightedBase d).real univ ≤ H.C := by
  obtain ⟨hm,_,hi⟩ := H.density hd
  rw [← V.weightedBase_mass hm] at hi
  exact ⟨⟨hi.trans_lt ENNReal.ofReal_lt_top⟩,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans_eq
      (ENNReal.toReal_ofReal H.upper_pos.le)⟩

/-- For Lemma 6.3. Transport of the density.
The forward future map cancels one inverse branch. Thus
the new density is the original density at the next future. -/
theorem weightedBase_backward (hd : Measurable d) :
    (V.weightedBase d).map (backward T.B) = V.weightedBase (d ∘ T.F) := by
  have hp := V.E.inverse_preserves
  have hm : Measurable (fun p : X × (ℕ → ι) => (d ∘ T.F) p.1) :=
    (hd.comp T.strips.invariant.measurable).comp measurable_fst
  ext S hs
  rw [Measure.map_apply hp.measurable hs,weightedBase,weightedBase,
    withDensity_apply _ (hp.measurable hs),withDensity_apply _ hs]
  have he := setLIntegral_map (μ := V.E.m) hs hm hp.measurable
  rw [hp.map_eq] at he
  simpa only [comp_apply,backward,T.strips.right] using he.symm

/-- Inverse return of a dominated measure.
The one-step visit inequality costs at most the exponential
factor, including when the incoming measure has smaller mass. -/
theorem visit_backward (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    {n : Measure (X × (ℕ → ι))} {Θ : ℝ≥0∞}
    (hn : n ≤ Θ • V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))) :
    n.map (backward T.B) ≤ (Θ * ENNReal.ofReal (Real.exp (H.C * ε.val))) •
      V.weightedBase (fun x => ENNReal.ofReal (H.w ε x)) := by
  have hp := V.E.inverse_preserves
  have hf : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have hd := (H.measurable ε).ennreal_ofReal
  apply (Measure.map_mono hn hp.measurable).trans
  rw [Measure.map_smul _ hp.measurable.aemeasurable,V.weightedBase_backward hd,mul_smul]
  suffices hw : V.weightedBase ((fun x => ENNReal.ofReal (H.w ε x)) ∘ T.F) ≤
      ENNReal.ofReal (Real.exp (H.C * ε.val)) • V.weightedBase (fun x => ENNReal.ofReal (H.w ε x)) by
    exact fun s => mul_le_mul_right (hw s) Θ
  unfold weightedBase
  refine le_trans ?_ (withDensity_smul (μ := V.E.m) (ENNReal.ofReal (Real.exp (H.C * ε.val)))
    (hd.comp measurable_fst)).le
  apply withDensity_mono
  filter_upwards [hf.quasiMeasurePreserving.ae (H.bounds ε 1 le_rfl)] with p h
  simp only [Pi.smul_apply,smul_eq_mul,comp_apply,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by simpa using h.1)

end
end Flows.Framework.YoungStructure.Realization
