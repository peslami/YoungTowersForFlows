module

public import Flows.Anosov.Passages.PassageDiskSlopes

/-! # Flight time between two transverse disks -/

@[expose] public section
open Set Filter Manifold
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Charts Mixed
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b d e : Chart M} {p : M} {η h T : ℝ} {z : ℝ × ℝ}

/-- Travel time.
Remove the final height after flowing for a prescribed time from the initial disk. -/
def travel (A : Flow M) (d e : Chart M) (T : ℝ) (z : ℝ × ℝ) :=
  T - (e (A.act T (d.symm (z,0)))).2

/-- Local replacement.
Transfer the two mixed derivative identities across local equality. -/
theorem both_congr {f g k : ℝ × ℝ → ℝ} (h : Both f k z) (he : g =ᶠ[𝓝 z] f) :
    Both g k z := by
  have hd : fderiv ℝ g =ᶠ[𝓝 z] fderiv ℝ f :=
    he.eventually_nhds.mono fun _ h => Filter.EventuallyEq.fderiv_eq h
  filter_upwards [h,hd.eventually_nhds] with y hy he
  have ht : Tendsto (fun s => (s,y.2)) (𝓝 y.1) (𝓝 y) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hu : Tendsto (fun s => (y.1,s)) (𝓝 y.2) (𝓝 y) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨hy.1.congr_of_eventuallyEq ((ht.eventually he).mono fun _ h => DFunLike.congr_fun h _),
    hy.2.congr_of_eventuallyEq ((hu.eventually he).mono fun _ h => DFunLike.congr_fun h _)⟩

/-- Expression in smooth disk coordinates.
Compose the original disk parametrization with the inverse time coordinate. -/
theorem travel_expression (hb : Smooth b) (hp : p ∈ b.source)
    (hq : p ∈ d.source) (hz : d p = (z,0))
    (hs : ∀ᶠ q in 𝓝 p, (d q).2 = 0 → (b q).2 = (b p).2)
    (he : 0 < η) (he' : η ≤ 1) (ht : DiskAt A η e (A.act T p)) :
    ∃ f : ℝ × ℝ → ℝ, HolderSecond η f (surface b d z).swap ∧
      travel A d e T =ᶠ[𝓝 z] f ∘ Prod.swap ∘ surface b d := by
  obtain ⟨c,_,J,hc,ha,_,hJ,hf⟩ := ht
  have ht := ha.self_of_nhds.1
  let F := fun v : ℝ × ℝ => T - (J (c (A.act T (b.symm (v,(b p).2))))).2
  have hF : HolderSecond η F (b p).1 := by
    apply flight_second hb hc (b.map_source hp) _ _ he he'
    · erw [b.left_inv hp]
      assumption
    · erw [b.left_inv hp]
      assumption
  have hw : surface b d z = (b p).1 := by
    rw [surface,← hz,d.left_inv hq]
  refine ⟨F ∘ Prod.swap,?_,?_⟩
  · rw [hw]
    have h₁ : ContDiffAt ℝ 3 Prod.swap (b p).1.swap :=
      contDiffAt_snd.prodMk contDiffAt_fst
    exact HolderSecond.comp (f := Prod.swap) (x := (b p).1.swap)
      (g := F) hF (HolderSecond.of_three h₁ he.le he') he.le he'
  have hd : (z,(0:ℝ)) ∈ d.target := hz ▸ d.map_source hq
  let r := fun y : ℝ × ℝ => (y,(0:ℝ))
  have hr : ContinuousAt r z := continuousAt_id.prodMk continuousAt_const
  have hu := (d.symm.continuousAt hd).tendsto
  rw [← hz,d.left_inv hq,hz] at hu
  have hv := hu.comp hr.tendsto
  have hv' := (A.spatial T).continuous.continuousAt.tendsto.comp hv
  filter_upwards [hv.eventually hs,hv.eventually (b.open_source.mem_nhds hp),
    hr.eventually (d.open_target.mem_nhds hd),hv'.eventually hf] with y hs hm hy hf
  have hh : (b (d.symm (y,0))).2 = (b p).2 := hs (by erw [d.right_inv hy])
  change d.symm (y,0) ∈ b.source at hm
  change (e (A.act T (d.symm (y,0)))).2 = _ ∧ _ at hf
  simp only [travel,Function.comp_apply,Prod.swap_swap,F,surface]
  rw [hf.1,← hh,Prod.mk.eta,b.left_inv hm]
  rfl

/-- Local mixed derivatives.
Apply the regular mixed chain rule to the slope equations of the disk. -/
theorem travel_local (hd : A.Adapted d) (hq : p ∈ d.source) (hz : d p = (z,0))
    (h₁ : DiskAt A η d p) (h₂ : DiskAt A η e (A.act T p))
    (hU : RegularLine A A.unstable A.stable η) (hS : RegularLine A A.stable A.unstable η)
    (he : 0 < η) (he' : η ≤ 1) :
    ∃ k, Both (travel A d e T) k z ∧ Local η k z := by
  obtain ⟨b,h,J,hb,ha,hf,_,hs⟩ := h₁
  have hp := ha.self_of_nhds.1
  have hs' : ∀ᶠ q in 𝓝 p, (d q).2 = 0 → (b q).2 = (b p).2 :=
    hs.mono fun _ hh e => (hh.2 e).trans (hs.self_of_nhds.2 (by rw [hz])).symm
  obtain ⟨hu,hv,a,c,hm,h₃,h₄⟩ := disk_slopes hb hd ha hq hz hf hs' hU hS he he'
  obtain ⟨f,hF,hh⟩ := travel_expression hb hp hq hz hs' he he' h₂
  obtain ⟨k,hk,hl⟩ := hm.compose (f := f) hu hv h₃ h₄ he.le he' hF.1 hF.2
  exact ⟨k,both_congr hk hh,hl⟩

end Flows.Anosov.Passage
