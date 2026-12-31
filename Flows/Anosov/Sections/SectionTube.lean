module

public import Flows.Anosov.Sections.SectionReaches
public import Flows.Anosov.Passages.TransverseStrip
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! # Almost everywhere return to the transverse disk -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M]
open Transverse
variable {μ : Measure M} [IsFiniteMeasure μ] {m : Measure (ℝ × ℝ)} {b : Chart M}
    {D : Set (ℝ × ℝ)} {r : ℝ}

/-- On any Borel subset of the disk with positive transverse
mass, a pair of points is joined in time greater than any prescribed T.
The tube over the set has a common positive time width. -/
theorem tube_visit (hb : A.Adapted b) (hi : InBox μ b m)
    (hv : ∀ s, MeasurePreserving (A.act s) μ μ)
    (hd : MeasurableSet D) (hD : m D ≠ 0)
    (hr : 0 < r) (hu : D ×ˢ Icc (0:ℝ) r ⊆ b.target) (T : ℝ) :
    ∃ x ∈ D, ∃ y ∈ D, ∃ s > T, A.act s (disk b x) = disk b y := by
  let E := D ×ˢ Icc (0:ℝ) r
  have hm : MeasurableSet E := hd.prod measurableSet_Icc
  have hn : μ (b.symm '' E) ≠ 0 := by
    rw [hi E hu hm,Measure.prod_prod,Real.volume_Icc,sub_zero]
    exact mul_ne_zero hD (ENNReal.ofReal_ne_zero_iff.mpr hr)
  let t := max 1 (T+r+1)
  obtain ⟨_,⟨⟨x,a⟩,⟨hx,ha⟩,rfl⟩,n,hn',⟨y,c⟩,⟨hy,hc⟩,he⟩ :=
    (hv t).exists_mem_iterate_mem (image_meas b.symm hu hm).nullMeasurableSet hn
  have hi' (n : ℕ) (p : M) : (A.act t)^[n] p = A.act (n*t) p := by
    induction n with
    | zero => simp [A.zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,A.add,Nat.cast_succ,add_mul,one_mul,add_comm]
  rw [hi',hb.2.2.2.1 _ _ (hu ⟨hx,ha⟩),hb.2.2.2.1 _ _ (hu ⟨hy,hc⟩)] at he
  change A.act c (disk b y) = A.act (n*t) (A.act a (disk b x)) at he
  refine ⟨x,hx,y,hy,-c+(n*t+a),?_,?_⟩
  · have h₁ : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn'
    have h₂ : 1 ≤ t := le_max_left _ _
    have h₃ : T+r+1 ≤ t := le_max_right _ _
    nlinarith [ha.1,hc.2]
  rw [← A.add,← A.add,← he,A.add,neg_add_cancel,A.zero]

/-- The two directions of recurrence use the same
short tube and transverse measure. -/
theorem ae_reaches (hb : A.Adapted b) (hi : InBox μ b m)
    (hv : ∀ s, MeasurePreserving (A.act s) μ μ)
    (hd : IsCompact D) (hr : 0 < r) (hu : D ×ˢ Icc (0:ℝ) r ⊆ b.target) (T : ℝ) :
    ∀ᵐ z ∂m.restrict D, disk b z ∈ A.reaches (disk b '' D) T ∧
      disk b z ∈ A.backward.reaches (disk b '' D) T := by
  classical
  have hc : ContinuousOn (disk b) D :=
    b.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hz => hu ⟨hz,left_mem_Icc.mpr hr.le⟩)
  have hs := (hd.image_of_continuousOn hc).isClosed
  let f := D.piecewise (disk b) (fun _ => disk b 0)
  have hf : Measurable f := hc.measurable_piecewise continuousOn_const hd.measurableSet
  have he (x) (hx : x ∈ D) : f x = disk b x := by simp [f,hx]
  have hh : ∀ S : Set M, MeasurableSet S →
      (∀ x ∈ D, ∀ y ∈ D, ∀ s > T, A.act s (disk b x) = disk b y →
        disk b x ∈ S ∨ disk b y ∈ S) → ∀ᵐ z ∂m.restrict D, disk b z ∈ S := by
    intro S hS H
    have hm := hd.measurableSet.inter (hf hS).compl
    have hn : m (D ∩ (f ⁻¹' S)ᶜ) = 0 := by
      by_contra h
      obtain ⟨x,hx,y,hy,s,ht,ha⟩ := tube_visit hb hi hv hm h hr
        ((prod_mono inter_subset_left Subset.rfl).trans hu) T
      rcases H x hx.1 y hy.1 s ht ha with h₁|h₂
      · exact hx.2 (show f x ∈ S by rwa [he x hx.1])
      exact hy.2 (show f y ∈ S by rwa [he y hy.1])
    have he' : ∀ᵐ z ∂m, z ∉ D ∩ (f ⁻¹' S)ᶜ := ae_iff.mpr (by simp only [not_not]; exact hn)
    rw [ae_restrict_iff' hd.measurableSet]
    filter_upwards [he'] with z hz hD
    rw [← he z hD]
    exact Classical.byContradiction fun h => hz ⟨hD,h⟩
  exact (hh _ (A.reaches_measurable hs T) (fun x _ y hy s ht ha =>
    Or.inl ⟨s,ht.le,y,hy,ha.symm⟩)).and
    (hh _ (A.backward.reaches_measurable hs T) (fun x hx y _ s ht ha =>
      Or.inr ⟨s,ht.le,x,hx,by rw [backward_act,← ha,A.add,neg_add_cancel,A.zero]⟩))


end Flows.Anosov.Flow
