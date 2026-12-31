module

public import Flows.Anosov.Geometry.BoxLabels
public import Flows.Anosov.Geometry.DiskLabel

/-! # Combining two local first integrals -/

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
variable {d : Chart M} {H : Coordinates → ℝ × ℝ}

/-- Change of chart for a label.
Pull the derivative identities back through the coordinate change. -/
theorem change_label (A : Flow M) (hb : Smooth b) (hd : Smooth d) (hp : p ∈ b.source)
    (hq : p ∈ d.source) (hg : ContDiffAt ℝ 1 G (b p)) (v : TangentSpace I₃ p) :
    fderiv ℝ (G ∘ backward A b d 0) (d p) (coords d p v) =
      fderiv ℝ G (b p) (coords b p v) := by
  have hx := d.map_source hq
  have hy : A.act (-0) (d.symm (d p)) ∈ b.source := by
    rw [neg_zero,A.zero,d.left_inv hq]
    exact hp
  have hf := backward_regular A hb hd hx hy
  have h := backward_apply A hb hd hx hy (coords d p v)
  have he : A.act 0 = id := funext A.zero
  erw [hd.left hq,push,neg_zero,d.left_inv hq,he,mfderiv_id] at h
  have hh : backward A b d 0 (d p) = b p := by
    rw [backward,d.left_inv hq,neg_zero,A.zero]
  erw [fderiv_comp _ ((hh.symm ▸ hg : ContDiffAt ℝ 1 G _).differentiableAt one_ne_zero)
    (hf.differentiableAt (by decide)),ContinuousLinearMap.comp_apply,h,hh]
  rfl

/-- Transport of all label properties.
Use the inverse map at time zero to change smooth charts. -/
theorem Label.change (hg : Label A b L K η p G) (hd : Smooth d)
    (hq : p ∈ d.source) (he : 0 < η) (he' : η ≤ 1) :
    Label A d L K η p (G ∘ backward A b d 0) := by
  have hy : A.act (-0) (d.symm (d p)) ∈ b.source := by
    rw [neg_zero,A.zero,d.left_inv hq]
    exact hg.source
  have hh : backward A b d 0 (d p) = b p := by
    rw [backward,d.left_inv hq,neg_zero,A.zero]
  have hr := backward_regular A hg.smooth hd (d.map_source hq) hy
  have hr' : HolderDerivative η G (backward A b d 0 (d p)) := hh.symm ▸ hg.regular
  refine ⟨hd,hq,hr'.comp (HolderDerivative.of_two he.le he' hr) he.le,
    by rw [Function.comp_apply,hh,hg.origin],?_,?_⟩
  · filter_upwards [hg.first,b.open_source.mem_nhds hg.source,d.open_source.mem_nhds hq,
      (b.continuousAt hg.source).eventually (hg.regular.1.eventually (by simp))]
      with q hq hp hd' hG
    have h := change_label A hg.smooth hd hp hd' hG
    exact ⟨(h _).trans hq.1,fun v hv => (congrArg Prod.fst (h _)).trans (hq.2 _ hv)⟩
  obtain ⟨w,hw,hn⟩ := hg.second
  exact ⟨w,hw,by rw [change_label A hg.smooth hd hg.source hq hg.regular.1]; exact hn⟩


/-- Pair of labels with time.
Take the two first integrals and use the time coordinate of the first. -/
def pair (G H : Coordinates → ℝ × ℝ) (x : Coordinates) : Coordinates :=
  (((G x).1,(H x).1),(G x).2)

/-- Regularity of paired coordinates.
Use the regularity of the two labels and coordinate projections. -/
theorem pair_regular (hG : HolderDerivative η G x) (hH : HolderDerivative η H x)
    (he : 0 < η) (he' : η ≤ 1) : HolderDerivative η (pair G H) x :=
  (((HolderDerivative.of_two he.le he' contDiffAt_fst).comp hG he.le).prodMk
    ((HolderDerivative.of_two he.le he' contDiffAt_fst).comp hH he.le)).prodMk
      ((HolderDerivative.of_two he.le he' contDiffAt_snd).comp hG he.le)

/-- Differential of paired coordinates.
Differentiate each component separately. -/
theorem pair_deriv (hG : DifferentiableAt ℝ G x) (hH : DifferentiableAt ℝ H x)
    (v : Coordinates) :
    fderiv ℝ (pair G H) x v = (((fderiv ℝ G x v).1,(fderiv ℝ H x v).1),
      (fderiv ℝ G x v).2) := by
  have h := ((hasFDerivAt_fst.comp x hG.hasFDerivAt).prodMk
    (hasFDerivAt_fst.comp x hH.hasFDerivAt)).prodMk (hasFDerivAt_snd.comp x hG.hasFDerivAt)
  exact DFunLike.congr_fun h.fderiv v

/-- Composition with a manifold chart.
Apply the chain rule from manifold to Euclidean coordinates. -/
theorem composed_deriv {F : Coordinates → Coordinates} (hb : Smooth b)
    (hp : p ∈ b.source) (hf : ContDiffAt ℝ 1 F (b p)) :
    ContMDiffAt I₃ Iᶜ 1 (F ∘ b) p ∧ ∀ v : TangentSpace I₃ p,
      mfderiv I₃ Iᶜ (F ∘ b) p v = fderiv ℝ F (b p) (coords b p v) := by
  have h₁ := hb.1.contMDiffAt (b.open_source.mem_nhds hp)
  have h₂ : ContMDiffAt Iᶜ Iᶜ 1 F (b p) := hf.contMDiffAt
  refine ⟨h₂.comp p (h₁.of_le (by decide)),fun v => ?_⟩
  rw [mfderiv_comp_apply p (h₂.mdifferentiableAt one_ne_zero)
    (h₁.mdifferentiableAt (by decide)),mfderiv_eq_fderiv]
  rfl

/-- Formula for the paired differential.
Evaluate the paired coordinates on each tangent vector. -/
theorem pair_formula (hb : Smooth b) (hp : p ∈ b.source)
    (hF : ContDiffAt ℝ 1 (pair G H) (b p))
    (hG : ContDiffAt ℝ 1 G (b p)) (hH : ContDiffAt ℝ 1 H (b p)) (v : TangentSpace I₃ p) :
    mfderiv I₃ Iᶜ (pair G H ∘ b) p v =
      (((fderiv ℝ G (b p) (coords b p v)).1,(fderiv ℝ H (b p) (coords b p v)).1),
        (fderiv ℝ G (b p) (coords b p v)).2) :=
  ((composed_deriv hb hp hF).2 v).trans
    (pair_deriv (hG.differentiableAt one_ne_zero) (hH.differentiableAt one_ne_zero) _)


/-- Independence of the paired labels.
Check the two strong directions and the unit flow speed. -/
theorem together (hg : Label A b A.stable A.unstable η p G)
    (hh : Label A b A.unstable A.stable η p H)
    (he : 0 < η) (he' : η ≤ 1) :
    HolderDerivative η (pair G H) (b p) ∧ pair G H (b p) = 0 ∧
    (∀ᶠ q in 𝓝 p, Labels.Along A (pair G H ∘ b) q) ∧
    Labels.Transverse A (pair G H ∘ b) p := by
  have hr := pair_regular hg.regular hh.regular he he'
  refine ⟨hr,by simp [pair,hg.origin,hh.origin],?_,?_⟩
  · have hc := b.continuousAt hg.source
    filter_upwards [hg.first,hh.first,b.open_source.mem_nhds hg.source,
      hc.eventually (hr.1.eventually (by simp)),hc.eventually (hg.regular.1.eventually (by simp)),
      hc.eventually (hh.regular.1.eventually (by simp))] with q h₁ h₂ hq hf hg' hh'
    have h := pair_formula hg.smooth hq hf hg' hh'
    refine ⟨⟨(composed_deriv hg.smooth hq hf).1,?_⟩,fun v hv => ?_,fun w hw => ?_⟩
    · rw [h,h₁.1,h₂.1]
    · rw [h]
      exact h₁.2 v hv
    · rw [h]
      exact h₂.2 w hw
  obtain ⟨v,hv,hn⟩ := hg.second
  obtain ⟨w,hw,hm⟩ := hh.second
  have h := pair_formula hg.smooth hg.source hr.1 hg.regular.1 hh.regular.1
  exact ⟨⟨v,hv,by rw [h]; exact hn⟩,⟨w,hw,by rw [h]; exact hm⟩⟩

/-- Local coordinates from regular lines.
Construct labels for the two projected fields before moving them to one chart. -/
theorem coordinates (p : M) (hu : RegularLine A A.unstable A.stable η)
    (hs : RegularLine A A.stable A.unstable η) (he : 0 < η) (he' : η ≤ 1) :
    ∃ (b : Chart M) (F : Coordinates → Coordinates), Smooth b ∧ p ∈ b.source ∧
      HolderDerivative η F (b p) ∧ F (b p) = 0 ∧
      (∀ᶠ q in 𝓝 p, Labels.Along A (F ∘ b) q) ∧ Labels.Transverse A (F ∘ b) p := by
  obtain ⟨b,_,h⟩ := disk_label p A.stable_line A.unstable_line hs he he'
  obtain ⟨_,_,h'⟩ := disk_label p A.unstable_line A.stable_line hu he he'
  obtain ⟨G,hg⟩ := h.extend (fun t q v => (A.invariant t q v).1.mpr) he he'
  obtain ⟨_,hh⟩ := h'.extend (fun t q v => (A.invariant t q v).2.mpr) he he'
  exact ⟨b,_,h.smooth,h.source,together hg (hh.change h.smooth h.source he he') he he'⟩

end Flows.Anosov.Flow.Normal
