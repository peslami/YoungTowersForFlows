module

public import Flows.Anosov.Geometry.DiskCoordinate

/-! # Extending a disk label along trajectories -/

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
  {f : ℝ × ℝ →L[ℝ] ℝ} {l : ℝ × ℝ → ℝ}
variable {G : Coordinates → ℝ × ℝ}

/-- Surjectivity of tangent transport.
The inverse time map provides an inverse differential. -/
theorem push_surjective (A : Flow M) (t : ℝ) (p : M) :
    Function.Surjective (A.push t p) := by
  let D : Space →L[ℝ] Space := A.push t p
  apply (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp
  intro v w he
  exact (A.push_inverse t p v).symm.trans ((congrArg (A.push (-t) (A.act t p)) he).trans
    (A.push_inverse t p w))

/-- Transported derivative identity.
The two output coordinates record the disk label and elapsed time. -/
def Through (A : Flow M) (b : Chart M) (h : ℝ) (l : ℝ × ℝ → ℝ)
    (G : Coordinates → ℝ × ℝ) (x : Coordinates) : Prop :=
  ∀ v : Coordinates, fderiv ℝ G (diskFlow A b h x) (fderiv ℝ (diskFlow A b h) x v)
    = (fderiv ℝ l x.1 v.1,v.2)

/-- Differentiation through the flow.
Differentiate the transported label and time identity. -/
theorem through (hd : DifferentiableAt ℝ (diskFlow A b h) x)
    (hg : DifferentiableAt ℝ G (diskFlow A b h x))
    (hl : DifferentiableAt ℝ l x.1)
    (he : G ∘ diskFlow A b h =ᶠ[𝓝 x] fun y => (l y.1,y.2)) :
    Through A b h l G x := by
  have hf := (hl.hasFDerivAt.comp x hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hh := (hg.hasFDerivAt.comp x hd.hasFDerivAt).unique (hf.congr_of_eventuallyEq he)
  exact fun v => DFunLike.congr_fun hh v

/-- Adaptation to an invariant direction.
The label is constant along the invariant direction and along time. -/
def Adapted (A : Flow M) (b : Chart M)
    (L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x))
    (G : Coordinates → ℝ × ℝ) (p : M) : Prop :=
  fderiv ℝ G (b p) (coords b p (A.X p)) = (0,1) ∧
    ∀ v ∈ L p, (fderiv ℝ G (b p) (coords b p v)).1 = 0

/-- Adaptation from the derivative identity.
Use invariance and the tangent decomposition on the disk. -/
theorem Through.adapted (hg : Through A b h l G (u,t)) (hb : Smooth b)
    (hx : (u,h) ∈ b.target) (hy : A.act t (b.symm (u,h)) ∈ b.source)
    (hd : DifferentiableAt ℝ (diskFlow A b h) (u,t)) (hX : (velocity A b (u,h)).2 ≠ 0)
    (hl : ∀ v ∈ L (b.symm (u,h)), fderiv ℝ l u (plane A b (b.symm (u,h)) v) = 0)
    (hi : ∀ t p v, A.push t p v ∈ L (A.act t p) → v ∈ L p) :
    Adapted A b L G (A.act t (b.symm (u,h))) := by
  constructor
  · rw [← time_vector hb hy hd]
    exact (hg (0,1)).trans (by simp)
  intro w hw
  obtain ⟨v,rfl⟩ := push_surjective A t (b.symm (u,h)) w
  rw [← push_vector hb hx hy hd hX]
  exact (congrArg Prod.fst (hg _)).trans (hl _ (hi _ _ v hw))

/-- Initial derivative of the extension.
At time zero recover the transverse derivative of the original label. -/
theorem Through.initial (hg : Through A b h l G (u,0)) (hb : Smooth b)
    (hx : (u,h) ∈ b.target) (hd : DifferentiableAt ℝ (diskFlow A b h) (u,0))
    (hX : (velocity A b (u,h)).2 ≠ 0) (v : TangentSpace I₃ (b.symm (u,h))) :
    (fderiv ℝ G (u,h) (coords b (b.symm (u,h)) v)).1 =
      fderiv ℝ l u (plane A b (b.symm (u,h)) v) := by
  have hy : A.act 0 (b.symm (u,h)) ∈ b.source := by
    rw [A.zero]
    exact b.map_target hx
  have hh := hg (components A b (b.symm (u,h)) v)
  rw [push_vector hb hx hy hd hX] at hh
  have he : A.act 0 = id := funext A.zero
  have he' : diskFlow A b h (u,0) = (u,h) := by
    change b (A.act 0 (b.symm (u,h))) = _
    rw [A.zero,b.right_inv hx]
  rw [he',push,he,mfderiv_id] at hh
  exact congrArg Prod.fst hh

/-- Extended label.
Require local regularity, adaptation and transversality to the second strong direction. -/
structure Label (A : Flow M) (b : Chart M)
    (L K : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)) (η : ℝ) (p : M)
    (G : Coordinates → ℝ × ℝ) : Prop where
  smooth : Smooth b
  source : p ∈ b.source
  regular : HolderDerivative η G (b p)
  origin : G (b p) = 0
  first : ∀ᶠ q in 𝓝 p, Adapted A b L G q
  second : ∃ w ∈ K p, (fderiv ℝ G (b p) (coords b p w)).1 ≠ 0

/-- Adaptation near the disk.
Use the derivative identity on a neighborhood where the chart contains all images. -/
theorem DiskLabel.along (h₀ : DiskLabel A b L K η p l)
    (hi : ∀ t p v, A.push t p v ∈ L (A.act t p) → v ∈ L p)
    (hd : ContDiffAt ℝ 1 (diskFlow A b (b p).2) ((b p).1,0))
    (hg : ∀ᶠ z in 𝓝 ((b p).1,(0:ℝ)), Through A b (b p).2 l G z) :
    ∀ᶠ z : Coordinates in 𝓝 ((b p).1,0),
      let q := A.act z.2 (b.symm (z.1,(b p).2))
      q ∈ b.source ∧ Adapted A b L G q := by
  let r := fun z : Coordinates => (z.1,(b p).2)
  have hx := b.map_source h₀.source
  have hc : ContinuousAt r ((b p).1,0) := continuousAt_fst.prodMk continuousAt_const
  have hc' := (b.symm.continuousAt (show r ((b p).1,0) ∈ b.target from hx)).comp (f := r) hc
  have hs : A.act 0 (b.symm (b p)) ∈ b.source := by
    rw [A.zero,b.left_inv h₀.source]
    exact h₀.source
  have hy : ContinuousAt (fun z : Coordinates => A.act z.2 (b.symm (r z))) ((b p).1,0) :=
    A.joint.continuousAt.comp (f := fun z : Coordinates => (z.2,b.symm (r z)))
      (continuousAt_snd.prodMk hc')
  filter_upwards [hg,hd.eventually (by simp),hc.eventually (b.open_target.mem_nhds hx),
    hy.eventually (b.open_source.mem_nhds hs),continuousAt_fst.eventually h₀.first]
    with z hz hd hx hy hl
  exact ⟨hy,hz.adapted h₀.smooth hx hy (hd.differentiableAt one_ne_zero) hl.1 hl.2 hi⟩

/-- Extension with a time coordinate.
Invert the map from the disk and keep track of the elapsed time. -/
theorem DiskLabel.extend_time (h₀ : DiskLabel A b L K η p l)
    (hi : ∀ t p v, A.push t p v ∈ L (A.act t p) → v ∈ L p)
    (he : 0 < η) (he' : η ≤ 1) :
    ∃ G J, Label A b L K η p G ∧ HolderDerivative η J (b p) ∧
      J (b p) = ((b p).1,0) ∧
      J ∘ diskFlow A b (b p).2 =ᶠ[𝓝 ((b p).1,0)] id ∧
      diskFlow A b (b p).2 ∘ J =ᶠ[𝓝 (b p)] id ∧
      ∀ z, (G z).2 = (J z).2 := by
  let F := diskFlow A b (b p).2
  let z : Coordinates := ((b p).1,0)
  have hx := b.map_source h₀.source
  have hz : F z = b p := by
    change b (A.act 0 (b.symm (b p))) = _
    rw [A.zero,b.left_inv h₀.source]
  have hX : (velocity A b (b p)).2 ≠ 0 := by
    rw [velocity,b.left_inv h₀.source]
    exact h₀.vertical
  have hd : HolderDerivative η F z := disk_regular A h₀.smooth hx he he'
  have hb := disk_bijective h₀.smooth hx (hd.1.differentiableAt one_ne_zero) hX
  obtain ⟨J,hJ,hz',h₁,h₂⟩ := hd.invert he.le hb
  rw [hz] at hJ hz' h₂
  let G : Coordinates → ℝ × ℝ := fun x => (l (J x).1,(J x).2)
  have hG : HolderDerivative η G (b p) := by
    have hfst : HolderDerivative η (Prod.fst ∘ J) (b p) :=
      (HolderDerivative.of_two he.le he' contDiffAt_fst).comp hJ he.le
    have hl : HolderDerivative η l ((Prod.fst ∘ J) (b p)) := by
      rw [Function.comp_apply,hz']
      exact h₀.regular
    exact (hl.comp hfst he.le).prodMk
      ((HolderDerivative.of_two he.le he' contDiffAt_snd).comp hJ he.le)
  have hg : ∀ᶠ y in 𝓝 z, Through A b (b p).2 l G y := by
    have hd' : Tendsto F (𝓝 z) (𝓝 (b p)) := hz ▸ hd.1.continuousAt
    have hfst : ContinuousAt Prod.fst z := continuousAt_fst
    filter_upwards [hd.1.eventually (by simp),hd'.eventually (hG.1.eventually (by simp)),
      hfst.eventually (h₀.regular.1.eventually (by simp)),h₁.eventuallyEq_nhds]
      with y hd hg hl hj
    apply through (hd.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)
      (hl.differentiableAt one_ne_zero)
    filter_upwards [hj] with x hx
    exact congrArg (fun v : Coordinates => (l v.1,v.2)) hx
  refine ⟨G,J,⟨h₀.smooth,h₀.source,hG,?_,?_,?_⟩,hJ,hz',h₁,h₂,fun _ => rfl⟩
  · simp [G,hz',z,h₀.origin]
  · have hJ' : Tendsto J (𝓝 (b p)) (𝓝 z) := hz' ▸ hJ.1.continuousAt
    have hc := b.continuousAt h₀.source
    filter_upwards [b.open_source.mem_nhds h₀.source,hc.eventually h₂,
      hc.eventually (hJ'.eventually (h₀.along hi hd.1 hg))] with q hq h₂ hq'
    exact (b.injOn hq'.1 hq h₂) ▸ hq'.2
  obtain ⟨w,hw,hn⟩ := h₀.second
  have ht := hg.self_of_nhds.initial h₀.smooth hx (hd.1.differentiableAt one_ne_zero) hX w
  change (fderiv ℝ G (b p) (coords b (b.symm (b p)) w)).1 = _ at ht
  rw [b.left_inv h₀.source] at ht
  exact ⟨w,hw,ht.symm ▸ hn⟩

/-- Extension of the label.
Restrict the conclusion to the regular label and its adaptation properties. -/
theorem DiskLabel.extend (h₀ : DiskLabel A b L K η p l)
    (hi : ∀ t p v, A.push t p v ∈ L (A.act t p) → v ∈ L p)
    (he : 0 < η) (he' : η ≤ 1) : ∃ G, Label A b L K η p G := by
  obtain ⟨G,_,hg,_⟩ := h₀.extend_time hi he he'
  exact ⟨G,hg⟩

end Flows.Anosov.Flow.Normal
