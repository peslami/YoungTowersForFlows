module

public import Flows.Anosov.Visits.VisitsMeasuredBox
public import Flows.Anosov.Geometry.HeightsHolder

/-! # Continuity of the circuit in four labels -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A}

/-- Origin difference.
Use Hölder continuity on the compact rectangle. -/
theorem continuous_D {b : Chart M} (R : Heights A b) (hs : IsCompact (R.I ×ˢ R.J)) :
    ContinuousOn (Function.uncurry R.D) (R.I ×ˢ R.J) := by
  obtain ⟨α,ha,h₀⟩ := Heights.holder A
  obtain ⟨K,_,h⟩ := h₀ R hs
  intro z hz
  have hd : Tendsto (fun x => K * dist x z ^ α) (𝓝[R.I ×ˢ R.J] z) (𝓝 0) := by
    have ht := tendsto_const_nhds (x := K) |>.mul
      ((Real.continuous_rpow_const ha.le).continuousAt.tendsto.comp
        (tendsto_id (x := 𝓝 z) |>.dist (tendsto_const_nhds (x := z))))
    simpa [Real.zero_rpow ha.ne',Function.comp_def] using ht.mono_left
      (nhdsWithin_le_nhds (s := R.I ×ˢ R.J))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hd
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.dist_eq]
  exact h x hx z hz

/-- Circuit from four differences.
Compose the shift function with the four corner maps. -/
theorem continuous_circuit (τ : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) {I J : Set ℝ}
    (hh : ∀ x ∈ I, ∀ z ∈ I, ∀ a ∈ J, ∀ b ∈ J,
      τ x z a b = (D z b - D z a) - (D x b - D x a))
    (hc : ContinuousOn (Function.uncurry D) (I ×ˢ J)) {X : Type} [TopologicalSpace X] {S : Set X}
    {f g y z : X → ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hy : ContinuousOn y S) (hz : ContinuousOn z S)
    (hf' : MapsTo f S I) (hg' : MapsTo g S I)
    (hy' : MapsTo y S J) (hz' : MapsTo z S J) :
    ContinuousOn (fun x => τ (f x) (g x) (y x) (z x)) S := by
  have hr : ∀ (u v : X → ℝ), ContinuousOn u S → ContinuousOn v S →
      MapsTo u S I → MapsTo v S J →
      ContinuousOn (fun x => D (u x) (v x)) S :=
    fun _ _ hu hv hu' hv' => hc.comp (hu.prodMk hv) fun _ hx => ⟨hu' hx,hv' hx⟩
  have hu := (((hr g z hg hz hg' hz').sub (hr g y hg hy hg' hy')).sub
    ((hr f z hf hz hf' hz').sub (hr f y hf hy hf' hy')))
  apply hu.congr
  exact (fun _ hx => hh _ (hf' hx) _ (hg' hx) _ (hy' hx) _ (hz' hx))

/-- Continuity on the labels.
Apply the circuit identity in an adapted box. -/
theorem circuit_on_labels (U : Passage.Box A) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ × ℝ =>
      (A.coefficients U.b).time p.1.1 p.1.2 p.2.1 p.2.2)
      ((labels U ×ˢ labels U) ×ˢ labels U ×ˢ labels U) :=
  continuous_circuit (A.coefficients U.b).time (outer_origin U).D (I := labels U) (J := labels U)
    (fun _ hx _ hg _ hy _ hz => (outer_origin U).TD hx hg hy hz)
    (continuous_D (outer_origin U) ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))) (f := fun p : (ℝ × ℝ) × ℝ × ℝ => p.1.1)
    (g := fun p => p.1.2) (y := fun p => p.2.1) (z := fun p => p.2.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ h => h.1.1) (fun _ h => h.1.2) (fun _ h => h.2.1) (fun _ h => h.2.2)

end Flows.Anosov.Records
