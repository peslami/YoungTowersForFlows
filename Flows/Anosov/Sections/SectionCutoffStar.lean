module

public import Flows.Anosov.Sections.SectionOrdinaryStar
public import Flows.Anosov.Scales.ScalesPlateau
public import Flows.Anosov.Visits.VisitsMeasuredVisits
public import Flows.Anosov.Records.RecordsWitnesses

/-! # Arbitrarily small first-return structures for reciprocal visits -/

@[expose] public section
open scoped ENNReal
open Set Filter MeasureTheory Real Flows.Framework Flows.Framework.Tower
noncomputable section
namespace Flows.Anosov
open Flow Transverse Visits Passage Relative Metric Scales
open Manifold
open scoped NNReal Topology
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Flow M} {U : Passage.Box A}
    {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)}
    {ε a d r T L : ℝ}

namespace Records.PlaqueDomain
variable (Q : PlaqueDomain U) {c ρ ζ K C : ℝ}




variable {P : Parameters A}

/-- Reciprocal visits on the same rectangle.
Choose the cutoff at positive height on the orbit of the disk center. -/
theorem cutoff_star {V : Volume M} {δ : ℝ}
    (B : ∀ U ∈ P.s, MeasuredBox μ U) (hU : U ∈ P.s)
    (hp : ∀ t, 0 < t → A.act t (disk U.b 0) ≠ disk U.b 0)
    {β : ℝ} (hw : Weight (labels U ×ˢ labels U) β (B U hU).H) (hβ : 0 < β)
    (hv : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V)
    (hd : ∀ W : Chart M, Flow.Normal.Smooth W → ContDiffOn ℝ 2 (chartDensity V W) W.target)
    (hδ : Regime (∫ x, divergence v x ∂μ) δ)
    (ho : CutoffDisplacements v δ L P B) (hL : L ≤ U.r)
    (hf : improper A (signed (divergence v) δ true) (disk U.b 0) ≠ ∞)
    {e : ℝ} (he' : 0 < e) :
    ∃ Q : PlaqueDomain U, Q.origins.I ⊆ ball (0:ℝ) e ∧ Q.origins.J ⊆ ball (0:ℝ) e ∧
      0 ∈ interior Q.origins.I ∧ 0 ∈ interior Q.origins.J ∧ Q.FirstReturnStar μ 1 := by
  let := A.compact
  obtain ⟨b,hb₀⟩ := (divergence_holder v hd).2
  let F := signed (divergence v) δ true
  have hF := signed_holder hb₀ δ true
  have hneg := signed_negative hμ ((hb₀.continuous one_pos).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) hδ true (.inl rfl)
  obtain ⟨w,hw',hdisp⟩ := ho |0 + (outer_origin U).u 0 0|
  obtain ⟨Q,I,J,hI,hJ,hi,hj,hb,hb',hx,hy,h₁,h₂,h₃,hs,⟨ε,_,ht⟩,ρ,ζ,K,C,H⟩ :=
    small_whole U hp (B U hU).inside hv (lt_min (lt_min he' hw') U.pos)
  have hi' : 0 ∈ interior Q.origins.I := by rwa [hI]
  have hj' : 0 ∈ interior Q.origins.J := by rwa [hJ]
  refine ⟨Q,hI.symm ▸ (hb.trans (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))),
    hJ.symm ▸ (hb'.trans (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))),hi',hj',?_⟩
  obtain ⟨t,ht₀,ht₁⟩ := exists_between (lt_min U.pos (one_pos : (0:ℝ) < 1))
  obtain ⟨hz,hz',hz''⟩ := center_height h₁ h₂ h₃ ht₀ (lt_min_iff.mp ht₁).1
  obtain ⟨χ,hχ,⟨D,hh⟩,hm,hc,hl,hu⟩ := tube_factor (Q := Q) (c := 1) hz
    (by rw [hz']; exact hi') (by rw [hz']; exact hj')
    (by rw [hz'']; exact ⟨ht₀,(lt_min_iff.mp ht₁).2⟩)
  let z := A.act t (disk U.b 0)
  have hfin : improper A F z ≠ ∞ := by
    rw [improper_split A (hF.continuous one_pos) ht₀.le] at hf
    intro htt
    exact hf (by rw [show improper A F (A.act t (disk U.b 0)) = ∞ from htt,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne',add_top])
  obtain ⟨k,φ,hφ,h₀,h₄⟩ := plateau_at (hF.continuous one_pos) hfin
  have hpos := measured_visits B hv he hμ one_pos hF hneg hφ hfin h₄ χ hχ hm
  obtain ⟨a,ha,ha'⟩ := exists_between (div_pos hpos (by norm_num : (0:ℝ) < 3))
  have hIb := hb.trans (ball_subset_ball (min_le_right _ _))
  have hJb := hb'.trans (ball_subset_ball (min_le_right _ _))
  have hw' : min (min e w) U.r ≤ w := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨R,_,hR⟩ := hdisp U hU hL 0 I 0 0 J.left J.right J.left J.right
    J.lt J.lt Subset.rfl le_rfl (interior_subset hi) (interior_subset hj) hIb hJb
    (hb.trans (ball_subset_ball hw')) (hb'.trans (ball_subset_ball hw')) k φ hφ h₀
  obtain ⟨hk,hX,hD⟩ := hR R le_rfl χ hχ ⟨D,hh⟩ hc
  rw [hI] at hl
  have hsub := (image_mono (inter_subset_left (s := tsupport χ)
    (t := {r | improper A F r ≤ ENNReal.ofReal R}))).trans hl
  refine measured_star B hU H hw hs ht hv he hμ hβ hx hy hI.symm hJ.symm
    (J := J.closed) hJ.subset J.lt hIb hJb h₁ h₂ h₃ one_pos hF hneg hχ hh hφ
    (.inl (h₀.self_of_nhdsWithin self_mem_Ici)) ha ha' hk hsub hX ?_ (hD hsub a ha ha')
  apply hu _ _ _ hX
  intro p h
  exact lt_of_le_of_ne (hχ.bounds p).1 (fun heq => by simp [visits,← heq] at h)
