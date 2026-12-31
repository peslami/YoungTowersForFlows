module

public import Flows.Anosov.Plante.PlanteExit

/-! # Uniform contraction of coordinate segments -/

@[expose] public section
open Set Filter Metric AffineMap
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
section
open Transverse
variable (d e : G.Transverse) (a : Axis) {u v : ℝ × ℝ}

/-- Confinement of a returned segment.
Apply the derivative bound until the image reaches the edge of the target neighborhood. -/
theorem Transverse.segment_stays {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hn : K.Nonempty) (hd : K ⊆ d.domain)
    (hc : Convex ℝ K) {z : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (he : closedBall z r ⊆ e.domain) :
    ∀ᶠ n in atTop, ∀ u ∈ K, ∀ v ∈ K, a.label u = a.label v →
      G.moveInt (a.step n) (d.point u) ∈ e.chart.source ∩ e.chart ⁻¹' ball z (r/2) →
      G.moveInt (a.step n) (d.point v) ∈ e.chart.source ∩ e.chart ⁻¹' ball z r := by
  obtain ⟨R,hR⟩ := isBounded_iff.mp hK.isBounded
  filter_upwards [d.derivative_small e a hK hn hd (isCompact_closedBall z r)
    ⟨z,mem_closedBall_self hr.le⟩ he (R := R) (half_pos hr)] with n h u hu v hv ha hx
  let f := fun s : ℝ => G.moveInt (a.step n) (d.point (lineMap u v s))
  have h₁ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) := hc.lineMap_mem hu hv hs
  have hf : ContinuousOn f (Icc 0 1) := by
    intro t ht
    exact (((G.moveInt_continuous _).continuousAt.comp
      (d.point_continuous (hd (h₁ t ht)))).comp
      hasDerivAt_lineMap.continuousAt).continuousWithinAt
  have h₀ : f 0 ∈ e.chart.source ∩ e.chart ⁻¹' ball z (r/2) := by
    simpa only [f,lineMap_apply_zero] using hx
  have h₂ : a.label (v-u) = 0 := by cases a <;> exact sub_eq_zero.mpr ha.symm
  have h₃ : ‖v-u‖ ≤ R := by rw [← dist_eq_norm]; exact hR hv hu
  have h₄ : MapsTo f (Icc 0 1) (e.chart.source ∩ e.chart ⁻¹' ball z r) := by
    apply stays_chart e.chart hr he hf h₀
    intro s hs hs₁ hs₂
    have hi := d.along e (a.step n) s (hd (h₁ s hs)) hs₁
    refine ⟨?_,hi.differentiableAt⟩
    change ‖deriv (d.transition e (a.step n) ∘ lineMap u v) s‖ ≤ _
    rw [hi.deriv]
    exact h _ (h₁ s hs) hs₁ hs₂ _ h₂ h₃
  simpa only [f,lineMap_apply_one] using h₄ (right_mem_Icc.mpr zero_le_one)

/-- Small diameter near a given image point.
Choose a chart neighborhood of small ambient diameter. -/
theorem Transverse.segment_near {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hn : K.Nonempty) (hd : K ⊆ d.domain)
    (hc : Convex ℝ K) {ε : ℝ} (hε : 0 < ε) (x : G.level 0) :
    ∃ U : Set (G.level 0), IsOpen U ∧ x ∈ U ∧
      ∀ᶠ n in atTop, ∀ u ∈ K, ∀ v ∈ K, a.label u = a.label v →
      G.moveInt (a.step n) (d.point u) ∈ U →
      dist (G.moveInt (a.step n) (d.point u)) (G.moveInt (a.step n) (d.point v)) < ε := by
  obtain ⟨e,hx⟩ := G.transverse x
  have hx' : x ∈ e.chart.source := hx
  have hz := e.chart.map_source hx'
  have ha : e.chart.symm ⁻¹' ball x (ε/2) ∈ 𝓝 (e.chart x) :=
    (e.chart.symm.continuousAt hz)
      (by rw [e.chart.left_inv hx']; exact ball_mem_nhds x (half_pos hε))
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.chart.open_target.mem_nhds hz) ha)
  have h₁ {y} (hy : y ∈ e.chart.source ∩ e.chart ⁻¹' ball (e.chart x) r) :
      dist y x < ε/2 := by
    have hy' : e.chart.symm (e.chart y) ∈ ball x (ε/2) :=
      (hs (ball_subset_closedBall hy.2)).2
    rwa [e.chart.left_inv hy.1,mem_ball] at hy'
  refine ⟨_,e.chart.isOpen_inter_preimage (isOpen_ball (x := e.chart x) (ε := r/2)),
    ⟨hx',mem_ball_self (x := e.chart x) (half_pos hr)⟩,?_⟩
  filter_upwards [d.segment_stays e a hK hn hd hc hr (fun _ h => (hs h).1)]
    with n h u hu v hv h₀ h₂
  exact (dist_triangle_right _ _ x).trans_lt
    ((add_lt_add (h₁ ⟨h₂.1,(show e.chart (G.moveInt (a.step n) (d.point u)) ∈ ball (e.chart x) r from ball_subset_ball (half_le_self hr.le) h₂.2)⟩)
      (h₁ (h u hu v hv h₀ h₂))).trans_eq (add_halves ε))

/-- Uniform contraction on compact convex sets.
Take a finite cover of the section by target neighborhoods. -/
theorem Transverse.contraction {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hd : K ⊆ d.domain) (hc : Convex ℝ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ K, ∀ v ∈ K, a.label u = a.label v →
      dist (G.moveInt (a.step n) (d.point u)) (G.moveInt (a.step n) (d.point v)) < ε := by
  rcases K.eq_empty_or_nonempty with h|h
  · simp [h]
  let := isCompact_iff_compactSpace.mp (G.level_compact 0)
  choose U ho hx hu using d.segment_near a hK h hd hc hε
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  filter_upwards [(eventually_all_finset s).mpr (fun x _ => hu x)]
    with n hn u h₁ v h₂ h₃
  obtain ⟨x,hx,hU⟩ := mem_iUnion₂.mp
    (hs (mem_univ (G.moveInt (a.step n) (d.point u))))
  exact hn x hx u h₁ v h₂ h₃ hU

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
