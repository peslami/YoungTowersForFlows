module

public import Flows.Anosov.Plante.CircuitRaise

/-! # Small segments with small initial heights -/

@[expose] public section
open Manifold Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Adapted
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}
  {z : ℝ × ℝ}

/-- Continuity of the integrand.
Vary both endpoints and the parameter of the segment. -/
theorem along_continuous (hb : A.Adapted b)
    {X : Type} [TopologicalSpace X] {p : X} {u v : X → ℝ × ℝ} {t : X → ℝ}
    (hu : ContinuousAt u p) (hv : ContinuousAt v p) (ht : ContinuousAt t p)
    (hp : (side (u p) (v p) (t p),(0:ℝ)) ∈ b.target) :
    ContinuousAt (fun w => A.along b (u w) (v w) (t w)) p := by
  obtain ⟨r,s,h,_,_,hh,he⟩ := hb.1
  let I := Ioo (-r) r
  let J := Ioo (-s) s
  have hd := hb.continuous_coefficients (I := I) (J := J) (fun w hw => by
    rw [he]; exact ⟨hw,neg_neg_of_pos hh,hh⟩)
  rw [he] at hp
  have hn : I ×ˢ J ∈ 𝓝 (side (u p) (v p) (t p)) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp.1
  have hs : ContinuousAt (fun w => side (u w) (v w) (t w)) p :=
    ((continuousAt_const.sub ht).smul hu).add (ht.smul hv)
  have h₁ := (hd.first.continuousAt hn).comp (f := fun w => side (u w) (v w) (t w)) hs
  have h₂ := (hd.second.continuousAt hn).comp (f := fun w => side (u w) (v w) (t w)) hs
  unfold along
  simp_rw [pull_linear]
  exact (h₁.mul (hv.sub hu).fst).add (h₂.mul (hv.sub hu).snd)

/-- Uniform estimate on short segments.
Use compactness of the parameter interval at the degenerate segment. -/
theorem short (hb : A.Adapted b) (hz : (z,(0:ℝ)) ∈ b.target)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in 𝓝 (z,z), ∀ s ∈ Icc (0:ℝ) 1,
      dist (side w.1 w.2 s) z < ε ∧ (side w.1 w.2 s,(0:ℝ)) ∈ b.target ∧
      |A.along b w.1 w.2 s| < ε := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
  intro s _
  have hs : side z z s = z := by rw [side,← add_smul,sub_add_cancel,one_smul]
  have hU : ContinuousAt (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.1) ((z,z),s) :=
    continuousAt_fst.fst
  have hV := (continuousAt_fst (p := ((z,z),s))).snd
  have hT := continuousAt_snd (p := ((z,z),s))
  have hd := hb.along_continuous hU hV hT (by simpa only [hs] using hz)
  have hl : ContinuousAt (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => side w.1.1 w.1.2 w.2) ((z,z),s) :=
    ((continuousAt_const.sub hT).smul hU).add (hT.smul hV)
  have hi : (side z z s,(0:ℝ)) ∈ b.target := by rwa [hs]
  have hn : |A.along b z z s| < ε := by simpa [along] using he
  have hpoint : ∀ᶠ w in 𝓝 ((z,z),s), (side w.1.1 w.1.2 w.2,(0:ℝ)) ∈ b.target :=
    (hl.prodMk_nhds continuousAt_const) (b.open_target.mem_nhds hi)
  exact ((hl.dist continuousAt_const).eventually (gt_mem_nhds (by simpa [hs] using he))).and
    (hpoint.and
      (hd.abs.eventually (gt_mem_nhds hn)))

variable {X : Type} {l : Filter X} {u v : X → ℝ × ℝ} {T : X → ℝ}

/-- Control of the lifted segment.
Keep all intermediate heights near the initial height. -/
theorem close (hb : A.Adapted b) (hz : (z,(0:ℝ)) ∈ b.target)
    (hu : Tendsto u l (𝓝 z)) (hv : Tendsto v l (𝓝 z)) (ht : Tendsto T l (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in l, ∀ s ∈ Icc (0:ℝ) 1,
      dist (side (u w) (v w) s,A.height b (u w) (v w) (T w) s) (z,0) < ε := by
  have he' := half_pos he
  filter_upwards [(hu.prodMk_nhds hv).eventually (hb.short hz he'),
    (Metric.tendsto_nhds.mp ht _ he')] with w hw hw'
  intro s hs
  rw [Prod.dist_eq,Real.dist_eq,sub_zero,height]
  have h₁ : dist (side (u w) (v w) s) z < ε/2 := (hw s hs).1
  have hi : |∫ a in (0:ℝ)..s, A.along b (u w) (v w) a| ≤ ε/2 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/2) ?_).trans ?_
    · intro a ha
      rw [Real.norm_eq_abs]
      have ha' := uIoc_subset_uIcc ha
      rw [uIcc_of_le hs.1] at ha'
      exact (hw a ⟨ha'.1,ha'.2.trans hs.2⟩).2.2.le
    rw [sub_zero,abs_of_nonneg hs.1]
    exact mul_le_of_le_one_right he'.le hs.2
  rw [Real.dist_eq,sub_zero] at hw'
  exact max_lt (h₁.trans (half_lt_self he))
    ((abs_sub _ _).trans_lt ((add_lt_add_of_lt_of_le hw' hi).trans_eq (add_halves ε)))

/-- Limit of the final height.
Let both endpoints approach a common point and the initial height tend to zero. -/
theorem advance_limit (hb : A.Adapted b) (hz : (z,(0:ℝ)) ∈ b.target)
    (hu : Tendsto u l (𝓝 z)) (hv : Tendsto v l (𝓝 z)) (ht : Tendsto T l (𝓝 0)) :
    Tendsto (fun w => A.advance b (u w) (v w) (T w)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  filter_upwards [hb.close hz hu hv ht he] with w hw
  have h := hw 1 ⟨zero_le_one,le_rfl⟩
  rw [Prod.dist_eq] at h
  exact (lt_of_le_of_lt (le_max_right _ _) h)

/-- Existence of nearby lifts.
Choose the segment small enough for the entire lift to stay in the box. -/
theorem inside (hb : A.Adapted b) (hz : (z,(0:ℝ)) ∈ b.target)
    (hu : Tendsto u l (𝓝 z)) (hv : Tendsto v l (𝓝 z)) (ht : Tendsto T l (𝓝 0)) :
    ∀ᶠ w in l, A.Inside b (u w) (v w) (T w) := by
  obtain ⟨ε,he,hh⟩ := Metric.isOpen_iff.mp b.open_target _ hz
  filter_upwards [hb.close hz hu hv ht he] with w hw
  have hs : ∀ s ∈ Icc (0:ℝ) 1,
      (side (u w) (v w) s,A.height b (u w) (v w) (T w) s) ∈ b.target :=
    fun s h => hh (hw s h)
  refine ⟨?_,hs⟩
  intro s h
  exact (hb.along_continuous (continuousAt_const (y := u w)) (continuousAt_const (y := v w))
    (continuousAt_id (x := s)) (hb.base (hs s h))).continuousWithinAt

end Flows.Anosov.Flow.Adapted
