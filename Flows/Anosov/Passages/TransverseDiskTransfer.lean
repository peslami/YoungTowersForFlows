module

public import Flows.Anosov.Passages.TransverseFixedStrip

/-! # Transport of transverse measure between disks -/

@[expose] public section
open Set Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Transverse
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Uniform height margin.
Keep each short segment inside the adapted chart over the closed disk. -/
theorem margin (V : Passage.Box A) :
    ∃ r > 0, ∀ p ∈ V.outerBox, ∀ t ∈ Ioo (0:ℝ) r, A.act t p ∈ V.b.source ∧
      V.b (A.act t p) = ((V.b p).1,(V.b p).2+t) := by
  obtain ⟨a,b,h,_,_,_,ht⟩ := V.adapted.1
  have hz : ((0:ℝ × ℝ),2*V.r) ∈ V.b.target := by
    apply V.outer
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (by simp [V.pos.le]) (by
      change dist (2*V.r) (0:ℝ) ≤ _
      rw [Real.dist_eq,sub_zero,abs_of_pos (by have := V.pos; positivity)])
  rw [ht] at hz
  refine ⟨h-2*V.r,sub_pos.mpr hz.2.2,?_⟩
  intro p hp t hs
  have hm : ((V.b p).1,(V.b p).2+t) ∈ V.b.target := by
    have hx := V.b.map_source hp.1
    rw [ht] at hx ⊢
    have h₀ : dist (V.b p) 0 ≤ 2*V.r := hp.2
    rw [Prod.dist_eq] at h₀
    have hv : dist (V.b p).2 (0:ℝ) ≤ 2*V.r := (max_le_iff.mp h₀).2
    rw [Real.dist_eq,sub_zero] at hv
    exact ⟨hx.1,lt_add_of_lt_of_nonneg hx.2.1 hs.1.le,
      by linarith [(abs_le.mp hv).2,hs.2]⟩
  have he := V.at_height hp.1 hm
  rw [add_sub_cancel_left] at he
  rw [he]
  exact ⟨V.b.map_target hm,V.b.right_inv hm⟩

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    {m m' : Measure (ℝ × ℝ)} {D : Set (ℝ × ℝ)} {T : ℝ} {F : ℝ × ℝ → ℝ × ℝ}

/-- Transverse measure on projected sets.
Transport a common short strip and compare the two transverse masses. -/
theorem disk_transfer (U V : Passage.Box A)
    (hb : InBox μ U.b m) (he : InBox μ V.b m') (ht : MeasurePreserving (A.act T) μ μ)
    (hd : MeasurableSet D) (hm : MeasurableSet (F '' D)) (hi : InjOn F D)
    (hf : ∀ z ∈ D, disk U.b z ∈ U.outerBox ∧ U.b (disk U.b z) = (z,0) ∧
      A.act T (disk U.b z) ∈ V.outerBox ∧ (V.b (A.act T (disk U.b z))).1 = F z) :
    m D = m' (F '' D) := by
  obtain ⟨a,ha,hU⟩ := margin U
  obtain ⟨b,hb',hV⟩ := margin V
  refine fixed_strip (h := fun z => (V.b (A.act T (disk U.b z))).2) hb he ht hd hm hi
    (lt_min ha hb') ?_ ?_
  · rintro ⟨z,t⟩ ⟨hz,ht⟩
    obtain ⟨hu,hz',_⟩ := hf z hz
    obtain ⟨hv,hw⟩ := hU _ hu t ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
    have hx := U.b.map_source hv
    simpa only [hw,hz',zero_add] using hx
  intro z hz t hs
  obtain ⟨hu,hz',hv,hw⟩ := hf z hz
  obtain ⟨hx,hy⟩ := hU _ hu t ⟨hs.1,hs.2.trans_le (min_le_left _ _)⟩
  have ht' := U.b.map_source hx
  simp only [hy,hz',zero_add] at ht'
  have hh := hV _ hv t ⟨hs.1,hs.2.trans_le (min_le_right _ _)⟩
  rw [U.adapted.2.2.2.1 _ _ ht',A.add,add_comm T t,← A.add]
  rw [hw] at hh
  exact hh

end Flows.Anosov.Transverse
