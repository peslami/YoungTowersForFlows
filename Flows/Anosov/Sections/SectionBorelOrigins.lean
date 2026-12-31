module

public import Flows.Anosov.Visits.VisitsCompactOrigins
public import Flows.Anosov.Sections.SectionFirstOrigins

/-! # Borel changes of section origins -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {S : Set (ℝ × ℝ)}

/-- Restrict the Hölder estimate to the disk before
extending the height. No estimate on the complement is needed. -/
theorem disk_continuity {f : ℝ × ℝ → ℝ} {K α : ℝ} (ha : 0 < α)
    (h : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * dist x y ^ α) : ContinuousOn f S := by
  intro z hz
  have hd : Tendsto (fun x => K * dist x z ^ α) (𝓝[S] z) (𝓝 0) := by
    have ht := tendsto_const_nhds (x := K) |>.mul
      ((Real.continuous_rpow_const ha.le).continuousAt.tendsto.comp
        (tendsto_id (x := 𝓝 z) |>.dist (tendsto_const_nhds (x := z))))
    simpa [Real.zero_rpow ha.ne',Function.comp_def] using ht.mono_left
      (nhdsWithin_le_nhds (s := S))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hd
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.dist_eq]
  exact h x hx z hz

/-- Both origins have continuous height on the closed
disk. Choose total Borel extensions agreeing at every disk label. -/
theorem Heights.borel_origins (K : Heights A b) (hs : IsCompact (K.I ×ˢ K.J)) :
    ContinuousOn (Function.uncurry K.s) (K.I ×ˢ K.J) ∧
    ContinuousOn (Function.uncurry K.u) (K.I ×ˢ K.J) ∧
    ∃ s u : ℝ × ℝ → ℝ, Measurable s ∧ Measurable u ∧
      ∀ z ∈ K.I ×ˢ K.J, s z = K.s z.1 z.2 ∧ u z = K.u z.1 z.2 := by
  classical
  obtain ⟨α,B,hα,_,h⟩ := Visits.holder_origin K hs
  obtain ⟨β,hβ,h'⟩ := Heights.holder A
  obtain ⟨C,_,hd⟩ := h' K hs
  have hu := disk_continuity (f := Function.uncurry K.u) hα h
  have hf := disk_continuity (f := Function.uncurry K.D) hβ hd
  have he : Function.uncurry K.s = Function.uncurry K.u + Function.uncurry K.D := by
    funext z
    exact Circulation.Form.difference _ _ _ _ _ _
  have hc : ContinuousOn (Function.uncurry K.s) (K.I ×ˢ K.J) := he.symm ▸ hu.add hf
  refine ⟨hc,hu,_,_,hc.measurable_piecewise (continuousOn_const (c := 0)) hs.measurableSet,
    hu.measurable_piecewise (continuousOn_const (c := 0)) hs.measurableSet,?_⟩
  intro z hz
  simp [hz,Function.uncurry]

/-- At labels with no disk return extend a measured pair
by a fixed label and time. The lower bound can be kept everywhere. -/
theorem extend_clock {X : Type} [MeasurableSpace X] {I : Set ℝ} {D : Set X}
    (h : MeasurableSet D) {x : ℝ} (hx : x ∈ I) {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) {c : ℝ}
    (hb : ∀ z ∈ D, f z ∈ I ∧ c ≤ g z) :
    ∃ (F : X → I) (t : X → ℝ), Measurable F ∧ Measurable t ∧
      (∀ z, c ≤ t z) ∧ (∀ z ∈ D, (F z : ℝ) = f z ∧ t z = g z) ∧
      ∀ z ∉ D, (F z : ℝ) = x ∧ t z = c := by
  classical
  let u := D.piecewise f (fun _ => x)
  have hu : ∀ z, u z ∈ I := by
    intro z
    by_cases hz : z ∈ D
    · simpa [u,hz] using (hb z hz).1
    simpa [u,hz] using hx
  refine ⟨fun z => ⟨u z,hu z⟩,D.piecewise g (fun _ => c),
    (hf.piecewise h measurable_const).subtype_mk (h := hu),hg.piecewise h measurable_const,?_,?_,?_⟩
  · intro z
    by_cases hz : z ∈ D
    · simpa [hz] using (hb z hz).2
    simp [hz]
  · intro z hz
    simp [u,hz]
  intro z hz
  simp [u,hz]

end Flows.Anosov.Flow
