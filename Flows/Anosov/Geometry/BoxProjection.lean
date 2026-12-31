module

public import Flows.Anosov.Geometry.BoxFinal

/-! # Projected line fields on a prescribed transverse disk -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Normal
open Flows.Anosov.Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {p : M} {x : Coordinates} {η t : ℝ}
variable {u : ℝ × ℝ} {h : ℝ}
variable {L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
variable {d : Chart M}

/-- Nonzero transverse projection.
A vector with nonzero projection in one transverse frame cannot project to zero in another. -/
theorem plane_ne (hd : Smooth d) (hp : p ∈ d.source)
    (hb : (coords b p (A.X p)).2 ≠ 0) (hx : (coords d p (A.X p)).2 ≠ 0)
    (v : TangentSpace I₃ p) (hv : plane A b p v ≠ 0) : plane A d p v ≠ 0 := by
  intro he
  have h := decompose (v := v) hx
  rw [he] at h
  let s := (coords d p v).2 / (coords d p (A.X p)).2
  have h' : (show Coordinates from coords d p v) = s •
      (show Coordinates from coords d p (A.X p)) :=
    h.trans (zero_add _)
  have h₁ := congrArg (mfderiv Iᶜ I₃ d.symm (d p)) h'
  erw [map_smul,hd.left hp,hd.left hp] at h₁
  apply hv
  erw [h₁,map_smul,plane_X hb,smul_zero]

/-- Transfer of a slope.
Project the representative chosen in one frame to the disk of a second frame. -/
def liftSlope (A : Flow M) (b d : Chart M) (z : Coordinates × ℝ) :=
  plane A d (b.symm z.1) (representative b (b.symm z.1) z.2)

/-- Regularity of slope transfer.
Use the smooth tangent map at time zero. -/
theorem lift_regular {z : Coordinates × ℝ} (hb : Smooth b) (hd : Smooth d)
    (hz : z.1 ∈ b.target) (hy : b.symm z.1 ∈ d.source)
    (hX : (coords d (b.symm z.1) (A.X (b.symm z.1))).2 ≠ 0) :
    ContDiffAt ℝ 2 (liftSlope A b d) z := by
  have hy' : A.act 0 (b.symm z.1) ∈ d.source := by rw [A.zero]; exact hy
  have h₁ := image_regular A hb hd hz hy'
  have h₂ := generator_regular A hb hd hz hy'
  have he : A.act 0 = id := funext A.zero
  have hx : (coords d (A.act 0 (b.symm z.1)) (A.X (A.act 0 (b.symm z.1)))).2 ≠ 0 := by
    rw [A.zero]
    exact hX
  apply (h₁.fst.sub ((h₁.snd.div h₂.snd hx).smul h₂.fst)).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro y
  change liftSlope A b d y = plane A d (A.act 0 (b.symm y.1))
    (A.push 0 (b.symm y.1) (representative b (b.symm y.1) y.2))
  rw [push,he,mfderiv_id]
  rfl

/-- Representative on the new disk.
Use the aligned frame to obtain a nonzero vector in the projected line. -/
theorem lift_vector (hL : letI := A.smooth; LineField L)
    (hK : letI := A.smooth; LineField K) (hb : Smooth b) (hd : Smooth d)
    (ha : Aligned A b L K p) (hp : p ∈ d.source) (hx : (coords d p (A.X p)).2 ≠ 0) :
    ∃ v ∈ L p, plane A d p v ≠ 0 ∧
      plane A d p v = plane A d p (representative b p (field A L b p)) := by
  obtain ⟨v,hv,hn⟩ := A.unit_section p hL
  obtain ⟨w,hw,hm⟩ := A.unit_section p hK
  have h₁ := ha.2.2.1 _ hv hn
  have h₂ := ha.2.2.2 _ hw hm
  have h := hb.slope ha.1 ha.2.1 (u := v) (w := w) ⟨h₁,h₂⟩
    (r := 0) (by simp)
  obtain ⟨k,hk,hk'⟩ := plane_slope h hx
  rw [zero_smul,add_zero] at hk'
  have hv' := plane_ne hd hp ha.2.1 hx v (by
    intro hv'
    rw [hv'] at h₁
    norm_num at h₁)
  refine ⟨k • v,(L p).smul_mem _ hv,?_,?_⟩
  · rw [map_smul]
    exact smul_ne_zero hk hv'
  rw [map_smul,field_ratio hL hv hn w,hk']

/-- Regular projected line on a disk.
Require a nonzero local section with Hölder derivative on the disk. -/
def Projected (A : Flow M) (d : Chart M) (L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x))
    (η : ℝ) (x : Coordinates) : Prop :=
  ∃ V : ℝ × ℝ → ℝ × ℝ, HolderDerivative η V x.1 ∧
    ∀ᶠ y in 𝓝 x.1, (y,x.2) ∈ d.target ∧ (velocity A d (y,x.2)).2 ≠ 0 ∧
      V y ≠ 0 ∧ ∃ v ∈ L (d.symm (y,x.2)), V y = plane A d (d.symm (y,x.2)) v

/-- Change of transverse disk.
Compose the inverse chart with the fixed height inclusion and the new chart. -/
theorem change_disk (A : Flow M) (hd : Smooth d) (hb : Smooth b)
    (hx : x ∈ d.target) (hp : d.symm x ∈ b.source) :
    ContDiffAt ℝ 2 (fun y : ℝ × ℝ => b (d.symm (y,x.2))) x.1 := by
  have h := backward_regular A hb hd (t := 0) hx (by rw [neg_zero,A.zero]; exact hp)
  have he : A.act 0 = id := funext A.zero
  unfold backward at h
  rw [neg_zero,he] at h
  exact h.comp x.1 (f := fun y => (y,x.2)) (contDiffAt_id.prodMk contDiffAt_const)

/-- Projection onto a specified disk.
Transfer the regular slope from a chart in the finite atlas. -/
theorem RegularLine.projected (hr : RegularLine A L K η)
    (hL : letI := A.smooth; LineField L) (hK : letI := A.smooth; LineField K)
    (he : 0 < η) (he' : η ≤ 1) (hd : Smooth d) (hx : x ∈ d.target)
    (hX : (velocity A d x).2 ≠ 0) :
    Projected A d L η x := by
  obtain ⟨ι,_,H,_,D,_,hD,h⟩ := hr
  obtain ⟨i,hp,hi⟩ := H.covers (d.symm x)
  let b := H.b i
  let r := fun y : ℝ × ℝ => (y,x.2)
  let s := fun y : ℝ × ℝ => b (d.symm (r y))
  let z := fun y : ℝ × ℝ => (s y,value A L b (s y))
  have hs : HolderDerivative η s x.1 :=
    HolderDerivative.of_two he.le he' (change_disk A hd (H.smooth i) hx hp)
  have hf : HolderDerivative η (value A L b) (s x.1) := by
    apply HolderDerivative.of_open he hD (H.openU i) hi
    exact fun y hy => ⟨(h i y hy).1.1,fun u hu _ => (h i u hu).2 y hy⟩
  have hz : HolderDerivative η z x.1 := hs.prodMk (hf.comp hs he.le)
  have hm : b.symm (z x.1).1 = d.symm x := b.left_inv hp
  have hv : ContDiffAt ℝ 2 (liftSlope A b d) (z x.1) :=
    lift_regular (H.smooth i) hd (b.map_source hp)
      (by rw [hm]; exact d.map_target hx) (by rw [hm]; exact hX)
  refine ⟨liftSlope A b d ∘ z,(HolderDerivative.of_two he.le he' hv).comp hz he.le,?_⟩
  have hc : ContinuousAt r x.1 := continuousAt_id.prodMk continuousAt_const
  have hy := (d.symm.continuousAt (show r x.1 ∈ d.target from hx)).comp (f := r) hc
  have h₁ := (velocity_regular A hd hx).continuousAt.snd.eventually_ne hX
  have ha : ∀ᶠ q in 𝓝 (d.symm x), Aligned A b L K q := by
    simpa only [b,(H.b i).left_inv hp] using H.aligned i _ (subset_closure hi)
  filter_upwards [hc (d.open_target.mem_nhds hx),hy.eventually ha,hc.eventually h₁]
    with y ht ha hv
  obtain ⟨v,hv',hn,hq⟩ := lift_vector hL hK (H.smooth i) hd ha (d.map_target ht) hv
  have ht' : (liftSlope A b d ∘ z) y = plane A d (d.symm (r y)) v := by
    have hh : b.symm (b (d.symm (r y))) = d.symm (r y) := b.left_inv ha.1
    exact (congrArg (fun q : M => plane A d q (representative b q (field A L b q))) hh).trans
      hq.symm
  exact ⟨ht,hv,ht'.symm ▸ hn,v,hv',ht'⟩

end Flows.Anosov.Flow.Normal
