module

public import Flows.Anosov.Visits.VisitsReferenceVisits

/-! # Positive visits at arbitrary points -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

variable {x y : ℝ} {F χ : M → ℝ} {η H : ℝ} {K : ℝ≥0} {φ : ℝ → ℝ}

/-- Translated observable.
Preserve the Hölder exponent and translate its improper integral. -/
theorem move_potential (A : Flow M) (s : ℝ) (hη : 0 < η) (hF : Framework.HolderControl F η H) :
    (∃ C : ℝ, Framework.HolderControl (F ∘ A.act s) η C) ∧
    ∀ p, improper A (F ∘ A.act s) p = improper A F (A.act s p) := by
  obtain ⟨L,hL,h'⟩ := Heights.fixed_time A s
  have hl := zero_le_one.trans hL
  refine ⟨⟨max H (H*L^η), hF.nonneg.trans (le_max_left _ _),
    fun p => (hF.bound _).trans (le_max_left _ _), ?_⟩, ?_⟩
  · intro p q
    refine (hF.variation _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg η)))
    rw [mul_assoc,← Real.mul_rpow hl dist_nonneg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (h' _ _) hη.le) hF.nonneg
  intro p
  apply lintegral_congr
  intro t
  have htotal : total A (F ∘ A.act s) t p = total A F t (A.act s p) := by
    simp only [total,Function.comp_apply,A.add,add_comm s]
  rw [htotal]

variable [MeasurableSpace M] {μ : Measure M}

/-- Stable support.
Use the lower interval bound at every interior label. -/
theorem MeasuredBox.support (B : MeasuredBox μ U) (hy : y ∈ ball (0:ℝ) U.r) :
    y ∈ (B.σ.restrict (labels U)).support := by
  let := B.second
  apply (Measure.mem_support_iff_forall y).mpr
  intro V hV
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨b,hb,hi,hj⟩ := right_labels hy hr
  have hm : 0 < B.σ (Icc y b) := by
    have hp := assigned_positive B.vertical hb hi Ioo_subset_Icc_self
    exact pos_of_ne_zero fun hz => hp.ne' (by simp [Measure.real,hz])
  apply hm.trans_le
  refine le_trans ?_ (measure_mono (hj.trans h))
  rw [Measure.restrict_apply measurableSet_Icc,inter_eq_self_of_subset_left
    (hi.trans (inner_labels U))]

variable [BorelSpace M] [IsFiniteMeasure μ]

/-- For Lemma 12.3. Positive visits under a fixed cutoff.
Allow every visit function positive near the chosen point after the plateau has been fixed. -/
theorem measured_visits (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hn : (∫ p, F p ∂μ) < 0)
    (h : Cutoff K φ) {p : M} (hf : improper A F p ≠ ∞)
    (hφ : ∀ᶠ u in 𝓝 (reciprocal A F p), φ u = 1) :
    ∀ χ : M → ℝ, Visit χ → (∀ᶠ q in 𝓝 p, 0 < χ q) →
      0 < ∫ q, visits A F χ φ q ∂μ := by
  obtain ⟨U,hU,hu⟩ := P.cover p
  let x := (U.b p).1.1
  let y := (U.b p).1.2
  let s := (U.b p).2
  have h₀ : U.b p ∈ ball 0 U.r := hu.2
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq] at h₀
  have hx : x ∈ ball (0:ℝ) U.r := (max_lt_iff.mp (max_lt_iff.mp h₀).1).1
  have hy : y ∈ ball (0:ℝ) U.r := (max_lt_iff.mp (max_lt_iff.mp h₀).1).2
  let R := disk_origin U (inner_labels U hx) (inner_labels U hy)
  let D := B U hU
  let := D.finite
  let := D.first
  let := D.second
  have hd : A.act s (disk U.b (R.a,R.d)) = p :=
    (U.adapted.2.2.2.1 _ _ (U.b.map_source hu.1)).symm.trans (U.b.left_inv hu.1)
  obtain ⟨⟨C,hC⟩,hg⟩ := move_potential A s hη hF
  have hc : (∫ q, (F ∘ A.act s) q ∂μ) < 0 :=
    (integral_time hp (hF.continuous hη).measurable s).trans_lt hn
  have ha := measured_at_label B hp he hμ hη hC hc hU hx hy
  have hq : improper A (F ∘ A.act s) (disk U.b (R.a,R.d)) = improper A F p := by
    rw [hg,hd]
  have hφ' : ∀ᶠ u in 𝓝 (reciprocal A (F ∘ A.act s) (disk U.b (R.a,R.d))), φ u = 1 := by
    unfold reciprocal
    rw [hq]
    exact hφ
  intro χ hχ hv
  have hχ' : Visit (χ ∘ A.act s) :=
    ⟨hχ.measurable.comp (hp s).measurable,fun q => hχ.bounds _⟩
  have hs : Tendsto (A.act s) (𝓝 (disk U.b (R.a,R.d))) (𝓝 p) :=
    hd ▸ (A.spatial s).continuous.continuousAt
  have h' := AtLabel.positive R rfl D.inside D.density (D.support hy) ha h hC hη
    (hq.trans_ne hf) hφ' _ hχ' (hs.eventually hv)
  have hv' : visits A (F ∘ A.act s) (χ ∘ A.act s) φ = visits A F χ φ ∘ A.act s := by
    funext z
    simp only [visits,Function.comp_apply,reciprocal,hg]
  rw [hv'] at h'
  exact h'.trans_eq (integral_time hp (h.visit hχ A (hF.continuous hη)).measurable s)

end Flows.Anosov.Visits
