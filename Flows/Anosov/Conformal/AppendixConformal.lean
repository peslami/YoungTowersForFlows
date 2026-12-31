module

public import Flows.Anosov.Conformal.AppendixImage

/-! # Conformality for holonomies and flow translations -/

@[expose] public section
open Set Filter MeasureTheory Real Function Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {φ : M → ℝ} {α K a R P r σ t : ℝ}

namespace LeafDistance
variable {D : LeafDistance A X a} {E : LeafDistance A Y a}
    {f : X → Y} {g : Y → X} {s : X → ℝ} {u : Y → ℝ} {W : Set X} {V : Set Y} {x : X}

/-- Translation of a terminal arc. Under an exact time
translation the terminal distances coincide after correcting the duration. -/
theorem translation (hf : Continuous f) (t : ℝ)
    (hp : ∀ p, E.point (f p) = A.act t (D.point p))
    (hd : ∀ b p q, E.d b (f p) (f q) = D.d (b+t) p q) :
    D.TransportAt E r f (fun _ => t) W x where
  tracking := by
    refine ⟨univ,univ_mem,0,le_rfl,hf.continuousOn,continuousOn_const,?_⟩
    intro p _ b _
    simp [hp,A.add]
  length := by
    refine fun η hη => ⟨univ,univ_mem,0,fun p _ b _ q _ h => ?_⟩
    rw [hd,sub_add_cancel]
    exact h.le.trans (le_add_of_nonneg_right hη.le)

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSpace Y] [BorelSpace Y]

/-- Conformal change on extended arcs. Both holonomies
satisfy the terminal arc length comparison in neighborhoods of the points
under consideration. The initial and image arcs need only be Borel. -/
theorem conformal (hφ : HolderControl φ α K) (hα : 0 < α) (ha : 0 < a) (hr : 0 < r)
    (P : ℝ) (hv : MeasurableSet V) (hf : MapsTo f W V) (hi : InvOn g f W V)
    (hg : ContinuousOn g V) (hu : ∀ p ∈ W, u (f p) = -s p)
    (h : ∀ p ∈ W, D.TransportAt E r f s W p) (h' : ∀ q ∈ V, E.TransportAt D r g u V q)
    {Z : Set X} (hz : MeasurableSet Z) (hw : Z ⊆ W) :
    E.leafMeasure ha φ P r (f '' Z) =
      ∫⁻ p in Z, ENNReal.ofReal (exp (D.density E φ P f s p)) ∂D.leafMeasure ha φ P r := by
  have hm : ∀ S ⊆ W, MeasurableSet S → MeasurableSet (f '' S) := by
    intro S hs hS
    have he : f '' S = V ∩ g ⁻¹' S := by
      ext y
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨hf (hs hp),by rw [mem_preimage,hi.1 (hs hp)]; exact hp⟩
      · rintro ⟨hy,hy'⟩
        exact ⟨g y,hy',hi.2 hy⟩
    rw [he]
    have hgm := (continuousOn_iff_continuous_domRestrict.mp hg).measurable
    have hb := (MeasurableEmbedding.subtype_coe hv).measurableSet_image.mpr (hgm hS)
    convert hb using 1
    ext q
    exact ⟨fun hq => ⟨⟨q,hq.1⟩,hq.2,rfl⟩, by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩⟩
  have hc : ContinuousOn (D.density E φ P f s) W := fun p hp =>
    ((h p hp).continuous hφ hα ha P).continuousWithinAt
  apply TimedCover.exact_density hz hw hi.1.injOn hm hc
  intro ε hε p hp
  obtain ⟨N,hn,hl⟩ := (h p hp).local_image hφ hα ha hr P hε
  obtain ⟨U,hU,hL⟩ := (h' _ (hf hp)).local_image hφ hα ha hr P hε
  have he := (h p hp).inverse_density (h' _ (hf hp)) (hi.1 hp) (hu p hp) hφ hα ha P
  obtain ⟨S,hS,_,_,hfc,_,_⟩ := (h p hp).tracking
  refine ⟨_,inter_mem hn ((hfc.continuousAt hS).preimage_mem_nhds hU),?_⟩
  intro B hb hB
  have hb' := hb.trans inter_subset_left
  rw [E.measure_eq ha (hm B hb' hB),D.measure_eq ha hB]
  refine ⟨hl B (fun _ hy => ⟨(hb hy).1,(hb hy).2.1⟩),?_⟩
  have ht : f '' B ⊆ V ∩ U := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨hf (hb' hq),(hb hq).2.2⟩
  have hh := hL (f '' B) ht
  rw [image_image,show (fun x => g (f x)) '' B = B from
    (show EqOn (fun x => g (f x)) id B from fun _ hx => hi.1 (hb' hx)).image_eq.trans
      (image_id _),he] at hh
  exact hh

/-- Conformal change under the flow. This identity holds
for every signed translation time and every Borel subset of the leaf. -/
theorem translate_measure (hφ : HolderControl φ α K) (hα : 0 < α) (ha : 0 < a) (hr : 0 < r)
    (P t : ℝ) (e : X ≃ₜ Y) (hp : ∀ p, E.point (e p) = A.act t (D.point p))
    (hd : ∀ b p q, E.d b (e p) (e q) = D.d (b+t) p q)
    {Z : Set X} (hz : MeasurableSet Z) :
    E.leafMeasure ha φ P r (e '' Z) =
      ∫⁻ p in Z, ENNReal.ofReal (exp (t*P - Visits.total A φ t (D.point p)))
        ∂D.leafMeasure ha φ P r := by
  have hp' (q) : D.point (e.symm q) = A.act (-t) (E.point q) := by
    rw [← e.apply_symm_apply q, hp, A.add, neg_add_cancel,A.zero,e.symm_apply_apply]
  have hd' (b p q) : D.d b (e.symm p) (e.symm q) = E.d (b + -t) p q := by
    simpa using (hd (b + -t) (e.symm p) (e.symm q)).symm
  have he := conformal hφ hα ha hr P MeasurableSet.univ (mapsTo_univ e univ)
    (show InvOn e.symm e univ univ from
      ⟨fun x _ => e.symm_apply_apply x,fun y _ => e.apply_symm_apply y⟩)
    e.symm.continuous.continuousOn (s := fun _ => t) (u := fun _ => -t)
    (fun _ _ => rfl) (fun _ _ => translation e.continuous t hp hd)
    (fun _ _ => translation e.symm.continuous (-t) hp' hd') hz (subset_univ _)
  simpa only [density,hp,fun p => (A.omega_flow φ P p t).1] using he

end LeafDistance
end Flows.Anosov.Flow
