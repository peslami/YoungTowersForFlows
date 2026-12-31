module

public import Flows.Anosov.Passages.PassageDiskDirections

/-! # Local regularity of the two disk slopes -/

@[expose] public section
open Set Filter Manifold
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Flow.Adapted Charts Mixed
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b d : Chart M} {p : M} {η h : ℝ} {z : ℝ × ℝ}

/-- Projected fields along the surface.
Use regularity under composition on the local disk. -/
theorem along_surface {L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
    (hq : p ∈ d.source) (hz : d p = (z,0))
    (hr : HolderDerivative η (surface b d) z)
    (hs : ∀ᶠ w in 𝓝 z, d.symm (w,0) ∈ b.source ∧ (b (d.symm (w,0))).2 = (b p).2)
    (hl : Projected A b L η (b p)) (he : 0 < η) :
    ∃ V : ℝ × ℝ → ℝ × ℝ, HolderDerivative η V z ∧
      ∀ᶠ y in 𝓝 z, V y ≠ 0 ∧ ∃ v ∈ L (d.symm (y,0)),
        V y = plane A b (d.symm (y,0)) v := by
  obtain ⟨V,hV,h⟩ := hl
  have ht : surface b d z = (b p).1 := by
    rw [surface,← hz,d.left_inv hq]
  rw [← ht] at hV h
  refine ⟨V ∘ surface b d,hV.comp hr he.le,?_⟩
  filter_upwards [hs,hr.1.continuousAt.eventually h] with y hy hv
  obtain ⟨_,_,hn,hw⟩ := hv
  have hm : b.symm (surface b d y,(b p).2) = d.symm (y,0) := by
    rw [surface,← hy.2,Prod.mk.eta,b.left_inv hy.1]
  rw [hm] at hw
  exact ⟨hn,hw⟩

/-- Transverse slope equations on the disk.
Apply the two cone bounds to ensure that the denominator stays nonzero. -/
theorem disk_slopes (hb : Smooth b) (hd : A.Adapted d)
    (ha : ∀ᶠ q in 𝓝 p, Aligned A b A.stable A.unstable q)
    (hq : p ∈ d.source) (hz : d p = (z,0))
    (hf : HolderDerivative η (d ∘ b.symm) (b p))
    (hs : ∀ᶠ q in 𝓝 p, (d q).2 = 0 → (b q).2 = (b p).2)
    (hU : RegularLine A A.unstable A.stable η) (hS : RegularLine A A.stable A.unstable η)
    (he : 0 < η) (he' : η ≤ 1) :
    let u := Prod.snd ∘ surface b d
    let v := Prod.fst ∘ surface b d
    HolderDerivative η u z ∧ HolderDerivative η v z ∧
    ∃ a c, Slopes u v a c z.1 z.2 ∧ HolderDerivative η a z ∧ HolderDerivative η c z := by
  intro u v
  have hp := ha.self_of_nhds.1
  have hx : (z,(0:ℝ)) ∈ d.target := hz ▸ d.map_source hq
  have hX : (Normal.velocity A b (b p)).2 ≠ 0 := by
    rw [Normal.velocity,b.left_inv hp]
    exact ha.self_of_nhds.2.1
  have hg := inverse_regular hb hd hp hq hf he.le
  rw [hz] at hg
  let r := fun y : ℝ × ℝ => (y,(0:ℝ))
  have hr : ContDiffAt ℝ 2 r z := contDiffAt_id.prodMk contDiffAt_const
  have ht := hg.comp (f := r) (HolderDerivative.of_two he.le he' hr) he.le
  have hR : HolderDerivative η (surface b d) z :=
    (HolderDerivative.of_two he.le he' contDiffAt_fst).comp ht he.le
  have hu : HolderDerivative η u z :=
    (HolderDerivative.of_two he.le he' contDiffAt_snd).comp hR he.le
  have hv : HolderDerivative η v z :=
    (HolderDerivative.of_two he.le he' contDiffAt_fst).comp hR he.le
  have hc := (d.symm.continuousAt hx).tendsto
  rw [← hz,d.left_inv hq,hz] at hc
  have hm : ∀ᶠ y in 𝓝 z, d.symm (y,0) ∈ b.source ∧
      (b (d.symm (y,0))).2 = (b p).2 := by
    filter_upwards [hr.continuousAt.eventually (hc.eventually ha),
      hr.continuousAt.eventually (hc.eventually hs),
      hr.continuousAt.eventually (d.open_target.mem_nhds hx)] with y hy hs ht
    exact ⟨hy.1,hs (by rw [d.right_inv ht])⟩
  obtain ⟨S,hS',h₁⟩ := along_surface hq hz hR hm
    (hS.projected A.stable_line A.unstable_line he he' hb (b.map_source hp) hX) he
  obtain ⟨U,hU',h₂⟩ := along_surface hq hz hR hm
    (hU.projected A.unstable_line A.stable_line he he' hb (b.map_source hp) hX) he
  let a := fun y => (S y).2/(S y).1
  let c := fun y => (U y).1/(U y).2
  have hi : ∀ᶠ y in 𝓝 z, (S y).1 ≠ 0 ∧ (U y).2 ≠ 0 ∧ |a y| < 1 ∧ |c y| < 1 ∧
      dy u y = a y*dy v y ∧ dx v y = c y*dx u y := by
    filter_upwards [hr.continuousAt.eventually (hc.eventually ha),
      hr.continuousAt.eventually (d.open_target.mem_nhds hx),
      hr.continuousAt.eventually (hg.1.eventually (by simp)),
      eventually_eventually_nhds.mpr hm,h₁,h₂] with y hy hq hg hm h₁ h₂
    obtain ⟨hn,v,hv,hV⟩ := h₁
    obtain ⟨hn',w,hw,hW⟩ := h₂
    rw [hV] at hn
    rw [hW] at hn'
    have hh := slope_identities hb hd hy (d.map_target hq) (d.right_inv hq)
      (hg.differentiableAt one_ne_zero) (hm.mono fun _ he => he.2) hv hw hn hn'
    unfold a c
    rw [hV,hW]
    exact ⟨(small_ratio ((aligned_cones hy v hn).1 hv)).1,
      (small_ratio ((aligned_cones hy w hn').2 hw)).1,hh⟩
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hi.self_of_nhds
  have ha := slope_ratio hS' he he' h₁
  have hc := inverse_ratio hU' he he' h₂
  refine ⟨hu,hv,a,c,⟨hu.1,hv.1,ha.1,hc.1,?_,hi.mono fun _ h => h.2.2.2.2.1,
    hi.mono fun _ h => h.2.2.2.2.2⟩,ha,hc⟩
  have hh : |c z*a z| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₃.le).trans_lt h₄
  exact sub_ne_zero.mpr ((le_abs_self _).trans_lt hh).ne'

end Flows.Anosov.Passage
