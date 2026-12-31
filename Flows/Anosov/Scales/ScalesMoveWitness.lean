module

public import Flows.Anosov.Scales.ScalesProjectedCut
public import Flows.Anosov.Visits.VisitsDivergenceHolder
public import Flows.Anosov.Visits.VisitsFiniteShift
public import Flows.Anosov.Scales.VisitsCoreImproper

/-! # Moving the witness on the stable plaque -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {R : TestArc P} {x y ε δ : ℝ} {V : Volume M}

/-- Stable comparison of finiteness.
Change both the stable coordinate and time origin. -/
theorem stable_finite {F : M → ℝ} {H : ℝ} (hF : Framework.HolderControl F 1 H)
    (hx : x ∈ R.I) (hf : improper A F (R.point x) ≠ ∞)
    (hy : y ∈ ball (0:ℝ) R.U.r) :
    improper A F (disk R.U.b (x,y)) ≠ ∞ := by
  have hc := hF.continuous one_pos
  have hz := R.full (Ioo_subset_Icc_self (R.inside R.label))
  have hp := (core_disk (R.inner hx) hz).1
  have he : R.U.b (disk R.U.b (x,R.y)) = ((x,R.y),(0:ℝ)) :=
    R.U.b.right_inv (R.U.toWindow.disk_target ⟨subset_closure (R.inner hx),subset_closure hz⟩)
  rw [R.point_eq] at hf
  have hg := (finite_shift A hc (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) _ _).mp hf
  obtain ⟨C,_,hs⟩ := core_improper one_pos hF (inner_labels R.U hy) 0
  have hu := (hs _ hp).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr hg))
  rw [he] at hu
  simp only [strong,Heights.oU,A.zero] at hu
  exact (finite_shift A hc (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) _ _).mp hu.ne

/-- Witness on an arbitrarily short interval.
Use the new normalization and the restricted derivative. -/
theorem TrackedAt.witness (ht : TrackedAt R x) (h : Passage.Reference A V)
    (hd : ∀ b : Chart M, Flow.Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target)
    (hw : R.ForwardWitness h δ x) (he : 0 < ε) :
    ∃ S : TestArc P, S.U = R.U ∧ S.s = 0 ∧ Icc S.a S.b ⊆ Icc R.a R.b ∧
      Icc S.a S.b ⊆ ball S.y ε ∧ S.ForwardWitness h δ x := by
  obtain ⟨hx,hf,L,hL,hg⟩ := hw
  obtain ⟨a,b,y,hy,hi,hε,hj⟩ := small_detection hx hL hg he
  have hy' := Ioo_subset_Icc_self hy
  have hf' := hi.trans R.full
  have hz := hf' hy'
  obtain ⟨W,hW⟩ := (P.limits R.U R.chart _ (subset_refl _) _ hf' ordConnected_Icc y hy').1
  have hh (u) (hu : u ∈ ball (0:ℝ) R.U.r) :
      ((u,y),0 + R.U.toWindow.heights.u u y) ∈ R.U.b.target := by
    have hk := (R.U.toWindow.accessible (z := (u,y)) ⟨hu,hz⟩).2.1.last
    simpa only [zero_add,Heights.u,Circulation.Form.unstableOrigin,
      Flow.advance,Flow.height,Flow.integral_x,Flow.integral_y] using hk
  let S : TestArc P := ⟨R.U,R.chart,_,convex_iff_ordConnected.mp (convex_ball _ _),subset_refl _,
    a,b,hy.1.trans hy.2,hf',Ioo a b,ordConnected_Ioo,subset_refl _,y,hy,0,hh,W,hW⟩
  have hu := R.inner hx
  have hn := ht.normalize hx hu hi hy' hW
  have hp := project_shorter hL hi (hW.weight ordConnected_Icc hu) hn
    (hy.1.trans hy.2) P.interval (P.smaller.trans P.unit).le
  refine ⟨S,rfl,rfl,hi,hε,?_⟩
  obtain ⟨_,_,hH⟩ := divergence_holder h hd
  have hF := signed_holder hH δ true
  have hq : improper A (signed (divergence h) δ true) (S.point x) ≠ ∞ := by
    rw [S.point_eq]
    exact (finite_shift A (hF.continuous one_pos) (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) _ _).mpr (stable_finite (R := R) hF hx hf hz)
  exact (S.witness_iff (L := L) h hu hq hp).mpr (hj.change (v := W x) Ioo_subset_Icc_self ordConnected_Icc hn)

end Flows.Anosov.Scales
