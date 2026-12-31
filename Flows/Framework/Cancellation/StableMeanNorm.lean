module

public import Flows.Framework.Cancellation.StableDisintegration

/-! # Contraction of averaging over the past -/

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

/-- Independence of the representative.
Pull back the full set of agreement and then take sections
over the conditional past measures. -/
theorem stableMean_congr (he : uncurry U =ᵐ[V.E.m.prod volume] uncurry W) :
    uncurry (V.stableMean U) =ᵐ[T.ν.prod volume] uncurry (V.stableMean W) := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  have hs := Measure.ae_ae_of_ae_compProd
    (V.past_first_preserves.quasiMeasurePreserving.ae_eq_comp he)
  simp only [heightKernel,ProbabilityTheory.Kernel.comap_apply] at hs
  exact hs.mono fun p hp => integral_congr_ae hp

/-- Contraction of the stable average.
At almost every future and height the square of the average
is bounded by the average of the square. Integrate this bound
over the future marginal and Lebesgue measure. -/
theorem stableMean_square (hm : Measurable (uncurry U))
    (hi : Integrable (fun p => uncurry U p ^ 2) (V.E.m.prod volume)) :
    Integrable (fun p => uncurry (V.stableMean U) p ^ 2) (T.ν.prod volume) ∧
    (∫ p, uncurry (V.stableMean U) p ^ 2 ∂T.ν.prod volume) ≤
      ∫ p, uncurry U p ^ 2 ∂V.E.m.prod volume := by
  obtain ⟨hs,hj,he⟩ := V.integral_stableMean (U := fun p s => U p s ^ 2) hi
  simp only [abs_of_nonneg (sq_nonneg (_ : ℝ))] at hj
  have hb : ∀ᵐ p ∂T.ν.prod (volume : Measure ℝ), uncurry (V.stableMean U) p ^ 2 ≤
      uncurry (V.stableMean (fun p s => U p s ^ 2)) p :=
    hs.mono fun p hp => height_mean_square (V.E.normalized p.1) (fun y => U (p.1,y) p.2) hp
  have ht : Integrable (fun p => uncurry (V.stableMean U) p ^ 2) (T.ν.prod volume) :=
    hj.mono' ((V.measurable_stableMean hm).pow_const _).aestronglyMeasurable
      (hb.mono fun p h => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h)
  exact ⟨ht,(integral_mono_ae ht hj hb).trans_eq he⟩

/-- Conversion to stable heights.
Add the shift of the origins to the argument of a profile
originally expressed in unstable heights. -/
def stableCoordinates (U : X × (ℕ → ι) → ℝ → ℝ) (p : X × (ℕ → ι)) (s : ℝ) :=
  U p (s+T.B.shift p.1 (V.π p.2))

/-- Full stable average.
The average takes values at heights over the stable origins. -/
def fullAverage (U : X × (ℕ → ι) → ℝ → ℝ) :=
  V.stableMean (V.stableCoordinates U)

/-- Translation over each base point.
Changing origins preserves the product with Lebesgue measure. -/
theorem stable_coordinates_preserve :
    MeasurePreserving (fun z : (X × (ℕ → ι)) × ℝ =>
      (z.1,z.2+T.B.shift z.1.1 (V.π z.1.2))) (V.E.m.prod volume) (V.E.m.prod volume) := by
  let _ : IsFiniteMeasure V.E.m := ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  exact (MeasurePreserving.id V.E.m).skew_product
    (g := fun p s => s+T.B.shift p.1 (V.π p.2))
    (measurable_snd.add (T.shift.comp ((measurable_fst.comp measurable_fst).prodMk
      (V.measurable.comp (measurable_snd.comp measurable_fst)))))
    (Eventually.of_forall fun p =>
      (measurePreserving_add_right volume (T.B.shift p.1 (V.π p.2))).map_eq)

/-- Square integral under a measure preserving map.
The identity applies also to projections which forget a coordinate. -/
theorem preserved_square {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {P : A → B} {h : B → ℝ} (hp : MeasurePreserving P μ ν)
    (hi : Integrable (fun z => h z ^ 2) ν) :
    Integrable (fun z => h (P z) ^ 2) μ ∧
    (∫ z, h (P z) ^ 2 ∂μ) = ∫ z, h z ^ 2 ∂ν := by
  have he := integral_map hp.measurable.aemeasurable
    (hi.aestronglyMeasurable.mono_measure hp.map_eq.le)
  rw [hp.map_eq] at he
  exact ⟨hp.integrable_comp_of_integrable hi,he.symm⟩

/-- For Lemma 6.1. Contraction of the full stable average.
The change of height preserves the square integral before averaging. -/
theorem fullAverage_square (hm : Measurable (uncurry U))
    (hi : Integrable (fun p => uncurry U p ^ 2) (V.E.m.prod volume)) :
    Integrable (fun p => uncurry (V.fullAverage U) p ^ 2) (T.ν.prod volume) ∧
    (∫ p, uncurry (V.fullAverage U) p ^ 2 ∂T.ν.prod volume) ≤
      ∫ p, uncurry U p ^ 2 ∂V.E.m.prod volume := by
  have hp := V.stable_coordinates_preserve
  obtain ⟨hj,he⟩ := preserved_square hp hi
  obtain ⟨hk,hb⟩ := V.stableMean_square (U := V.stableCoordinates U)
    (hm.comp hp.measurable) hj
  exact ⟨hk,hb.trans_eq he⟩

end
end Flows.Framework.YoungStructure.Realization
