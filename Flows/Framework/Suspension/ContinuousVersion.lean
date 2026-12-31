module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Continuous representatives from a bound on almost every pair

For two fixed points with full-measure sections, compare their values
through an intermediate point common to the sections. Full support
allows this intermediate point to approach either endpoint. Extend the
resulting uniformly continuous restriction to the whole space.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
namespace Flows.Framework.Representative
variable {X E : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace E]
    {ν : Measure X} [ν.IsOpenPosMeasure] {U : X → E} {A α : ℝ}

/-- Good section. Hold the first coordinate fixed
and impose the bound for almost every second coordinate. -/
def good (ν : Measure X) (U : X → E) (A α : ℝ) : Set X :=
  {x | ∀ᵐ y ∂ν, dist (U x) (U y) ≤ A * dist x y ^ α}

/-- Comparison on good sections. The intermediate
point disappears in the limit, with no loss in the constant. -/
theorem good_bound (ha : 0 < α) {x y : X} (hx : x ∈ good ν U A α)
    (hy : y ∈ good ν U A α) : dist (U x) (U y) ≤ A * dist x y ^ α := by
  have he : ∀ᵐ z ∂ν, dist (U x) (U y) ≤ A * dist x z ^ α + A * dist y z ^ α := by
    filter_upwards [hx,hy] with z h1 h2
    exact (dist_triangle_right _ _ (U z)).trans (add_le_add h1 h2)
  have hc (u : X) : Continuous (fun z => A * dist u z ^ α) :=
    continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
      (fun _ => Or.inr ha.le))
  have h := (Measure.dense_of_ae he).closure_eq
  have hs : IsClosed {z | dist (U x) (U y) ≤ A * dist x z ^ α + A * dist y z ^ α} :=
    isClosed_le continuous_const ((hc x).add (hc y))
  rw [hs.closure_eq] at h
  have hb := eq_univ_iff_forall.mp h y
  simpa [Real.zero_rpow ha.ne'] using hb

omit [MeasurableSpace X] in
/-- Uniform continuity. Continuity of the power bound
at zero suffices for the extension step. -/
theorem uniform {V : X → E} (ha : 0 < α)
    (h : ∀ x y, dist (V x) (V y) ≤ A * dist x y ^ α) : UniformContinuous V := by
  have hc : Continuous (fun r : ℝ => A * r ^ α) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr ha.le))
  refine Metric.uniformContinuous_iff.mpr fun ε he => ?_
  obtain ⟨δ,hd,hu⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε he
  refine ⟨δ,hd,fun x y hxy => (h x y).trans_lt ?_⟩
  have ht := hu (x := dist x y) (by simpa [Real.dist_eq,abs_of_nonneg dist_nonneg] using hxy)
  simp only [Real.dist_eq, Real.zero_rpow ha.ne',mul_zero,sub_zero] at ht
  exact (le_abs_self _).trans_lt ht

variable [SFinite ν] [CompleteSpace E]

/-- Extension with unchanged bound. The exceptional
set in the pair estimate need not be a union of exceptional sections
in the individual coordinates. -/
theorem exists_version (ha : 0 < α)
    (h : ∀ᵐ p ∂ν.prod ν, dist (U p.1) (U p.2) ≤ A * dist p.1 p.2 ^ α) :
    ∃ V : X → E, Continuous V ∧ V =ᵐ[ν] U ∧
      ∀ x y, dist (V x) (V y) ≤ A * dist x y ^ α := by
  let S := good ν U A α
  have he : ∀ᵐ x ∂ν, x ∈ S := Measure.ae_ae_of_ae_prod h
  have hd : Dense S := Measure.dense_of_ae he
  let f : S → E := fun x => U x.val
  have hf : UniformContinuous f :=
    uniform (A := A) ha (fun x y => good_bound (ν := ν) (U := U) ha x.property y.property)
  let V := hd.extend f
  have hv : Continuous V := (hd.uniformContinuous_extend hf).continuous
  have eq (x : S) : V x.val = U x.val := hd.extend_eq hf.continuous x
  refine ⟨V,hv,he.mono (fun x hx => eq ⟨x,hx⟩),?_⟩
  have hs : IsClosed {p : X × X | dist (V p.1) (V p.2) ≤ A * dist p.1 p.2 ^ α} :=
    isClosed_le ((hv.comp continuous_fst).dist (hv.comp continuous_snd))
      (continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const
        (fun _ => Or.inr ha.le)))
  have hsub : S ×ˢ S ⊆ {p : X × X | dist (V p.1) (V p.2) ≤ A * dist p.1 p.2 ^ α} := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change dist (V x) (V y) ≤ _
    rw [show V x = U x from eq ⟨x,hx⟩, show V y = U y from eq ⟨y,hy⟩]
    exact good_bound ha hx hy
  exact fun x y => closure_minimal hsub hs ((hd.prod hd) (x,y))

/-- Lemma 2.7 (Continuous representative). Full support gives
uniqueness among all continuous representatives. -/
theorem representative (ha : 0 < α)
    (h : ∀ᵐ p ∂ν.prod ν, dist (U p.1) (U p.2) ≤ A * dist p.1 p.2 ^ α) :
    ∃! V : X → E, Continuous V ∧ V =ᵐ[ν] U ∧
      ∀ x y, dist (V x) (V y) ≤ A * dist x y ^ α := by
  obtain ⟨V,hv,he,hb⟩ := exists_version ha h
  exact ⟨V,⟨hv,he,hb⟩,fun W hw => Measure.eq_of_ae_eq (hw.2.1.trans he.symm) hw.1 hv⟩

end Flows.Framework.Representative
