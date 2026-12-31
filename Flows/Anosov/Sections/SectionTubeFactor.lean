module

public import Flows.Anosov.Sections.SectionSmallWhole
public import Flows.Anosov.Visits.VisitsDivergenceHolder

/-! # A visit inside the stable tube -/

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



variable {Q} {z : M}

/-- An ordinary factor with small support. -/
theorem tube_factor (hz : z ∈ U.core)
    (hx : (U.b z).1.1 ∈ interior Q.origins.I)
    (hy : (U.b z).1.2 ∈ interior Q.origins.J)
    (ht : Q.origins.stableHeight z ∈ Ioo (0:ℝ) c) :
    ∃ χ : M → ℝ, Visit χ ∧ (∃ D, HolderControl χ 1 D) ∧
      (∀ᶠ p in 𝓝 z, 0 < χ p) ∧ tsupport χ ⊆ U.core ∧
      (fun w => (U.b w).1.1) '' tsupport χ ⊆ interior Q.origins.I ∧
      ∀ G : M → ℝ, (∀ p, 0 < G p → 0 < χ p) →
        ∀ Z : Set ℝ, (fun w => (U.b w).1.1) '' {p | 0 < G p} ⊆ Z → Q.InTube c G Z := by
  let := A.smooth
  have hb := U.b.continuousAt hz.1
  have h₁ := hb.fst.fst.eventually (isOpen_interior.eventually_mem hx)
  have h₂ := hb.fst.snd.eventually (isOpen_interior.eventually_mem hy)
  have hs := (Q.origins.borel_origins (Q.first.prod Q.second)).1
  have hm : Q.origins.I ×ˢ Q.origins.J ∈ 𝓝 (U.b z).1 :=
    prod_mem_nhds (mem_interior_iff_mem_nhds.mp hx) (mem_interior_iff_mem_nhds.mp hy)
  have hc := (hs _ (mem_of_mem_nhds hm)).continuousAt hm
  have h₃ : ContinuousAt Q.origins.stableHeight z := hb.snd.sub (hc.comp (f := fun x => (U.b x).1) hb.fst)
  have hg := h₃.eventually (isOpen_Ioo.eventually_mem ht)
  have H := ((U.open_core.eventually_mem hz).and h₁).and (h₂.and hg)
  obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓘(ℝ, Space)) z).mem_iff.mp H
  refine ⟨χ,⟨χ.continuous.measurable,fun _ => ⟨χ.nonneg,χ.le_one⟩⟩,
    scalar_holder A (χ.contMDiff.of_le (by simp)),?_,fun p hp => (hχ hp).1.1,
    image_subset_iff.mpr fun p hp => (hχ hp).1.2,?_⟩
  · filter_upwards [χ.eventuallyEq_one] with p hp
    rw [hp]
    exact one_pos
  intro G hG Z hZ p hp
  have hh := hχ (subset_tsupport _ (show p ∈ Function.support χ from (hG p hp).ne'))
  exact ⟨(U.b p).1,⟨interior_subset hh.1.2,interior_subset hh.2.1⟩,hZ ⟨p,hp,rfl⟩,
    Q.origins.stableHeight p,hh.2.2,(Q.origins.recover p hh.1.1.1).2.symm⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- Positive height above the reference point. -/
theorem center_height (h₁ : Q.origins.a = 0) (h₂ : Q.origins.d = 0)
    (h₃ : Q.origins.h = 0) {t : ℝ} (ht : 0 < t) (ht' : t < U.r) :
    let z := A.act t (disk U.b 0)
    z ∈ U.core ∧ U.b z = (0,t) ∧ Q.origins.stableHeight z = t := by
  intro z
  have hb : ((0,t) : Coordinates) ∈ ball 0 U.r := by
    rw [mem_ball,Prod.dist_eq]
    simpa [Real.norm_eq_abs,abs_of_pos ht] using And.intro U.pos ht'
  have hm := U.outer (ball_subset_closedBall (ball_subset_ball
    (show U.r ≤ 2*U.r by linarith [U.pos]) hb))
  have he : z = U.b.symm (0,t) := (U.adapted.2.2.2.1 _ _ hm).symm
  have hz : U.b z = (0,t) := he ▸ U.b.right_inv hm
  refine ⟨⟨he.symm ▸ U.b.map_target hm,show U.b z ∈ ball 0 U.r by rwa [hz]⟩,hz,?_⟩
  simp [Heights.stableHeight,hz,Heights.s,Circulation.Form.stableOrigin,h₁,h₂,h₃]
