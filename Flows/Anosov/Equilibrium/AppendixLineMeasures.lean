module

public import Flows.Anosov.Equilibrium.AppendixLineIsometry
public import Flows.Anosov.Equilibrium.AppendixCenterMeasures

/-! # Independence of the chosen complete arclength lift -/

@[expose] public section
open Set MeasureTheory Real Flows.Framework
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a : ℝ} {D E : LeafDistance A ℝ a} {φ : M → ℝ} {r α K : ℝ}

/-- Distances after changing the parametrization.
At each time the signed arclength coordinates differ by a translation and the initial sign. -/
theorem UnitLine.equal_lengths (h : D.UnitLine) (g : E.UnitLine)
    {e : ℝ ≃ₜ ℝ} {d : ℝ} (hd : |d| = 1) (he : ∀ z, HasDerivAt e d z)
    (hp : ∀ z, E.point (e z) = D.point z) (t x y : ℝ) :
    E.d t (e x) (e y) = D.d t x y := by
  let f := A.arcCoord (A.act t ∘ D.point) 0
  let k := A.arcCoord (A.act t ∘ E.point) 0
  let F := fun z => k (e z) - d * f z
  have hv (z : ℝ) : HasDerivAt F 0 z := by
    have hh := ((g.deriv_at t (e z)).comp z (he z)).sub ((h.deriv_at t z).const_mul d)
    rw [hp,mul_comm _ d,sub_self] at hh
    exact hh
  have hh := is_const_of_deriv_eq_zero (fun z => (hv z).differentiableAt)
    (fun z => (hv z).deriv) x y
  rw [g.length,h.length]
  change dist (k (e x)) (k (e y)) = dist (f x) (f y)
  rw [Real.dist_eq,Real.dist_eq,show k (e x) - k (e y) = d*(f x-f y) by
    unfold F at hh; linarith,abs_mul,hd,one_mul]

/-- The projected measure is intrinsic.
The translation formula at time zero identifies the measures, including endpoint sets. -/
theorem UnitLine.projected_eq (h : D.UnitLine) (g : E.UnitLine)
    (ha : 0 < a) (hr : 0 < r) (P : ℝ) (hφ : HolderControl φ α K) (hα : 0 < α)
    {I : Set ℝ} (hi : I.Nonempty) {p q : ℝ → ℝ} {l L b B : ℝ}
    (hp : LabelArc p I l L) (hq : LabelArc q I b B)
    (hc : ∀ z ∈ I, D.point (p z) = E.point (q z)) :
    projected p I (D.leafMeasure ha φ P r) = projected q I (E.leafMeasure ha φ P r) := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨e,d,hd,he,hm⟩ := h.align g (hc x hx)
  have hf (z) (hz : z ∈ I) : e (p z) = q z :=
    g.injective ha ((hm _).trans (hc z hz))
  ext S hs
  rw [hp.projected_apply _ hs,hq.projected_apply _ hs]
  have hz : MeasurableSet (p '' (S ∩ I)) := by
    have hh := hp.embedding.2.measurableSet_image' (measurable_subtype_coe hs)
    have hi' : I.domRestrict p '' ((Subtype.val : I → ℝ) ⁻¹' S) = p '' (S ∩ I) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z,⟨hz,z.property⟩,rfl⟩
      rintro ⟨z,⟨hz,hz'⟩,rfl⟩
      exact ⟨⟨z,hz'⟩,hz,rfl⟩
    rwa [hi'] at hh
  have hu := translate_measure (D := D) (E := E) hφ hα ha hr P 0 e
    (fun z => by rw [hm,A.zero]) (fun t u v => by rw [add_zero]; exact h.equal_lengths g hd he hm t u v) hz
  rw [image_image,image_congr (show EqOn (fun x => e (p x)) q (S ∩ I) from fun z h => hf z h.2)] at hu
  simpa [Visits.total] using hu.symm

end Flows.Anosov.Flow.LeafDistance
