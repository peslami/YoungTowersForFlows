module

public import Flows.Framework.Cancellation.PastReplacement

/-! # Weighted domination of the two endpoint measures -/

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
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}

variable {d : X → ℝ≥0∞} {Θ : ℝ≥0∞}

/-- Weighted disintegration.
The density is constant on each plaque and factors out
of the integral over the past. -/
theorem weightedBase_integral (hd : Measurable d)
    {f : X × (ℕ → ι) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂V.weightedBase d) =
      ∫⁻ x, d x * ∫⁻ y, f (x,y) ∂V.E.K x ∂T.ν := by
  let _ : IsFiniteMeasure T.ν := ⟨by rw [T.mass]; exact ENNReal.one_lt_top⟩
  let _ : IsMarkovKernel V.E.K := ⟨fun x => ⟨V.E.normalized x⟩⟩
  have hm : Measurable (fun p : X × (ℕ → ι) => d p.1) := hd.comp measurable_fst
  rw [weightedBase,lintegral_withDensity_eq_lintegral_mul _ hm hf,V.E.disintegration,
    Measure.lintegral_compProd (hm.mul hf)]
  apply lintegral_congr
  intro x
  exact lintegral_const_mul (d x) (hf.comp (measurable_const.prodMk measurable_id))

/-- Invariance under past replacement.
Integrating the replacement measures over the weighted base
recovers the weighted base on every measurable set. -/
theorem weightedBase_replace (h : Boxes.Geometry ν μ Z weights C α r B)
    (hd : Measurable d) :
    (V.weightedBase d).bind (V.replacePast B) = V.weightedBase d := by
  have hm := V.measurable_replacePast h
  ext S hs
  have hf : Measurable (fun p => V.replacePast B p S) :=
    (Measure.measurable_coe hs).comp hm
  have hg : Measurable (S.indicator (1 : X × (ℕ → ι) → ℝ≥0∞)) :=
    measurable_one.indicator hs
  rw [Measure.bind_apply hs hm.aemeasurable,V.weightedBase_integral hd hf,
    ← lintegral_indicator_one hs,V.weightedBase_integral hd hg]
  exact lintegral_congr fun x => congrArg (d x * ·) (V.replacePast_plaque h hs x)

/-- Domination after replacement.
Apply the incoming measure bound to each nonnegative
evaluation of the replacement measure. -/
theorem replacePast_le (h : Boxes.Geometry ν μ Z weights C α r B) (hd : Measurable d)
    {n : Measure (X × (ℕ → ι))} (hn : n ≤ Θ • V.weightedBase d) :
    n.bind (V.replacePast B) ≤ Θ • V.weightedBase d := by
  have hm := V.measurable_replacePast h
  have he : (Θ • V.weightedBase d).bind (V.replacePast B) = Θ • V.weightedBase d := by
    rw [Measure.bind_smul _ _ hm.aemeasurable,V.weightedBase_replace h hd]
  refine le_trans ?_ he.le
  apply Measure.le_iff.mpr
  intro S hs
  rw [Measure.bind_apply hs hm.aemeasurable,Measure.bind_apply hs hm.aemeasurable]
  exact lintegral_mono' hn le_rfl

/-- Two endpoint measures.
Start from an arbitrary measurable assignment of both
coordinates. Replace the past and then take one inverse return. -/
theorem visit_endpoints (h : Boxes.Geometry ν μ Z weights C α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    {A : Type*} [MeasurableSpace A] {n : Measure A} {p : A → X × (ℕ → ι)}
    (hp : Measurable p)
    (hn : n.map p ≤ Θ • V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))) :
    let m := V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))
    let q := n.bind (fun a => V.replacePast B (p a))
    q ≤ Θ • m ∧ q.map (backward T.B) ≤
      (Θ * ENNReal.ofReal (Real.exp (H.C * ε.val))) • m := by
  intro m q
  have hq : q ≤ Θ • m := by
    unfold q
    rw [← Measure.bind_map hp.aemeasurable (V.measurable_replacePast h).aemeasurable]
    exact V.replacePast_le h (H.measurable ε).ennreal_ofReal hn
  exact ⟨hq,V.visit_backward H ε hq⟩

end
end Flows.Framework.YoungStructure.Realization
