module

public import Flows.Anosov.Visits.VisitsLabelSquare
public import Flows.Anosov.Geometry.HeightsHolder

/-! # Changes of coordinates on compact rectangles -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} (R : Heights A b)

/-- Hölder estimate for the unstable origin.
Compare the two sides joining the center to each pair of labels. -/
theorem holder_origin (hs : IsCompact (R.I ×ˢ R.J)) :
    ∃ α K : ℝ, 0 < α ∧ 0 < K ∧ ∀ u ∈ R.I ×ˢ R.J, ∀ v ∈ R.I ×ˢ R.J,
      |R.u u.1 u.2 - R.u v.1 v.2| ≤ K * dist u v ^ α := by
  obtain ⟨α,ha,h⟩ := Heights.compact_sides A
  obtain ⟨B,C,hB,hC,h'⟩ := h b R.adapted _ hs ⟨(R.a,R.d),R.ha,R.hd⟩ R.target
  obtain ⟨K,hK,g⟩ := R.entire hs hB hC h'
  refine ⟨α,2*K,ha,by positivity,?_⟩
  intro u hu v hv
  have h₀ : (R.a,R.d) ∈ R.I ×ˢ R.J := ⟨R.ha,R.hd⟩
  have h₃ : (R.a,u.2) ∈ R.I ×ˢ R.J := ⟨R.ha,hu.2⟩
  have h₄ : (R.a,v.2) ∈ R.I ×ˢ R.J := ⟨R.ha,hv.2⟩
  have hy : dist (R.a,u.2) (R.a,v.2) ≤ dist u v := by
    rw [Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    exact le_max_right _ _
  have hz : dist (R.a,R.d) (R.a,R.d) ≤ dist u v := by rw [dist_self]; exact dist_nonneg
  have r := abs_le.mp (g _ h₃ _ hu _ h₄ _ hv (Or.inr ⟨rfl,rfl⟩) _ hy le_rfl)
  have s := abs_le.mp (g _ h₀ _ h₃ _ h₀ _ h₄ (Or.inl ⟨rfl,rfl⟩) _ hz hy)
  have val (x y : ℝ) : R.u x y = R.h + A.advance b (R.a,R.d) (R.a,y) 0 +
      A.advance b (R.a,y) (x,y) 0 := by
    simp only [Heights.u,Circulation.Form.unstableOrigin,advance,height,integral_x,integral_y]
    ring
  rw [val,val]
  apply abs_le.mpr
  constructor <;> linarith only [r,s]

/-- Continuity of both coordinate changes.
Move between strong unstable and ordinary height. -/
theorem continuous_shifts (hs : IsCompact (R.I ×ˢ R.J)) :
    ContinuousOn (shiftHeight (Function.uncurry R.u)) ((R.I ×ˢ R.J) ×ˢ univ) ∧
    ContinuousOn (shiftHeight (-Function.uncurry R.u)) ((R.I ×ˢ R.J) ×ˢ univ) := by
  obtain ⟨α,K,ha,_,h⟩ := holder_origin R hs
  have hu : ContinuousOn (Function.uncurry R.u) (R.I ×ˢ R.J) := by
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
  have hc := hu.comp (continuous_fst.continuousOn (s := (R.I ×ˢ R.J) ×ˢ (univ : Set ℝ)))
    (fun _ h => h.1)
  exact ⟨continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.add hc),
    continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.add hc.neg)⟩

end Flows.Anosov.Visits
