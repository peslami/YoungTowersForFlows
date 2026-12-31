module

public import Flows.Anosov.Passages.TransverseStrip

/-! # Transport by a fixed elapsed time -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Transverse
open Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} {m m' : Measure (ℝ × ℝ)} {b e : Chart M}
    {D : Set (ℝ × ℝ)} {r : ℝ}

/-- Mass after a fiberwise shift.
Measure each interval of heights at its image label. -/
theorem shifted_strip {F : ℝ × ℝ → ℝ × ℝ} {h : ℝ × ℝ → ℝ}
    (m' : Measure (ℝ × ℝ)) (hi : InjOn F D) (hm : MeasurableSet (F '' D))
    {S : Set Coordinates} (hs : MeasurableSet S)
    (he : ∀ y s, (y,s) ∈ S ↔ ∃ z ∈ D, ∃ t ∈ Ioo 0 r, F z = y ∧ h z + t = s) :
    (m'.prod volume) S = m' (F '' D) * ENNReal.ofReal r := by
  apply strip_mass _ hs hm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨h x,?_⟩
    ext s
    rw [mem_preimage,he]
    constructor
    · rintro ⟨z,hz,t,ht,ha,rfl⟩
      rw [hi hz hx ha]
      exact ⟨lt_add_of_pos_right _ ht.1,add_lt_add_right ht.2 _⟩
    intro ht
    exact ⟨x,hx,s-h x,⟨sub_pos.mpr ht.1,by linarith [ht.2]⟩,rfl,add_sub_cancel _ _⟩
  intro y hy
  apply eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨z,hz,_,_,ha,_⟩ := (he y t).mp ht
  exact hy ⟨z,hz,ha⟩

/-- Measurability and mass of a flow image.
Use the opposite time map to identify the preimage. -/
theorem image_act [ChartedSpace Space M] {A : Flow M} {T : ℝ}
    (h : MeasurePreserving (A.act T) μ μ) {B : Set M} (hb : MeasurableSet B) :
    MeasurableSet (A.act T '' B) ∧ μ (A.act T '' B) = μ B := by
  have he : A.act T '' B = A.act (-T) ⁻¹' B := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      rw [mem_preimage,A.add,neg_add_cancel,A.zero]
      exact hq
    exact fun hp => ⟨_,hp,by rw [A.add,add_neg_cancel,A.zero]⟩
  have hm : MeasurableSet (A.act T '' B) := he.symm ▸ hb.preimage (A.spatial (-T)).continuous.measurable
  refine ⟨hm,?_⟩
  have hpre : A.act T ⁻¹' (A.act T '' B) = B := by
    rw [he]
    ext p
    rw [mem_preimage,mem_preimage,A.add,neg_add_cancel,A.zero]
  exact (h.measure_preimage hm.nullMeasurableSet).symm.trans (congrArg μ hpre)

/-- Preservation of transverse mass.
Cancel the common positive length of the time strips. -/
theorem fixed_strip [ChartedSpace Space M] {A : Flow M} {T : ℝ}
    {F : ℝ × ℝ → ℝ × ℝ} {h : ℝ × ℝ → ℝ}
    (hb : InBox μ b m) (he : InBox μ e m') (ht : MeasurePreserving (A.act T) μ μ)
    (hd : MeasurableSet D) (hm : MeasurableSet (F '' D)) (hi : InjOn F D)
    (hr : 0 < r) (h₀ : D ×ˢ Ioo 0 r ⊆ b.target)
    (hf : ∀ z ∈ D, ∀ t ∈ Ioo 0 r, A.act T (b.symm (z,t)) ∈ e.source ∧
      e (A.act T (b.symm (z,t))) = (F z,h z+t)) :
    m D = m' (F '' D) := by
  let B := b.symm '' (D ×ˢ Ioo 0 r)
  have hB : MeasurableSet B := image_meas b.symm h₀ (hd.prod measurableSet_Ioo)
  obtain ⟨ha,hμ⟩ := image_act ht hB
  have hs : A.act T '' B ⊆ e.source := by
    rintro _ ⟨_,⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩,rfl⟩
    exact (hf z hz t ht).1
  let S := e '' (A.act T '' B)
  have hS : MeasurableSet S := image_meas e hs ha
  have hx : ∀ y s, (y,s) ∈ S ↔ ∃ z ∈ D, ∃ t ∈ Ioo 0 r, F z = y ∧ h z + t = s := by
    intro y s
    constructor
    · rintro ⟨_,⟨_,⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩,rfl⟩,hy⟩
      exact ⟨z,hz,t,ht,Prod.mk.inj ((hf z hz t ht).2.symm.trans hy)⟩
    rintro ⟨z,hz,t,ht,rfl,rfl⟩
    exact ⟨_,⟨_,⟨(z,t),⟨hz,ht⟩,rfl⟩,rfl⟩,(hf z hz t ht).2⟩
  have h₁ := he S (image_subset_iff.mpr (fun _ hx => e.map_source (hs hx))) hS
  have h₂ : e.symm '' S = A.act T '' B := by
    rw [show S = _ from rfl,image_image]
    exact EqOn.image_eq_self (fun _ hx => e.left_inv (hs hx))
  rw [h₂,hμ,shifted_strip m' hi hm hS hx] at h₁
  have h₃ := hb _ h₀ (hd.prod measurableSet_Ioo)
  rw [Measure.prod_prod,Real.volume_Ioo,sub_zero] at h₃
  exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mp
    (h₃.symm.trans h₁)

end Flows.Anosov.Transverse
