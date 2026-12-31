module

public import Flows.Anosov.Plante.CircuitCriterion
public import Flows.Anosov.Geometry.CircuitSplit
public import Flows.Anosov.Geometry.HeightsOrigins

/-! # Local circulation at any initial height -/

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}
    {z : ℝ × ℝ} {t : ℝ}

/-- Nearby lifts at a prescribed height.
Subtract the limiting height before applying the small segment estimate.
Openness at the original point keeps the whole lift in the box. -/
theorem Adapted.lift_near_height (hb : A.Adapted b) (hz : (z,t) ∈ b.target)
    {X : Type} {l : Filter X} {u v : X → ℝ × ℝ} {T : X → ℝ}
    (hu : Tendsto u l (𝓝 z)) (hv : Tendsto v l (𝓝 z)) (ht : Tendsto T l (𝓝 t)) :
    (∀ᶠ w in l, A.Inside b (u w) (v w) (T w)) ∧
    Tendsto (fun w => A.advance b (u w) (v w) (T w)) l (𝓝 t) := by
  have h₀ : Tendsto (fun w => T w - t) l (𝓝 0) := by
    simpa only [sub_self] using ht.sub_const t
  have h (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ w in l, ∀ s ∈ Icc (0:ℝ) 1,
        dist (side (u w) (v w) s,A.height b (u w) (v w) (T w) s) (z,t) < ε := by
    filter_upwards [hb.close (hb.base hz) hu hv h₀ he] with w hw
    intro s hs
    simpa only [Prod.dist_eq,Real.dist_eq,height,sub_zero,sub_right_comm (T w) t] using hw s hs
  constructor
  · obtain ⟨ε,he,hh⟩ := Metric.isOpen_iff.mp b.open_target _ hz
    filter_upwards [hb.inside (hb.base hz) hu hv h₀,h ε he] with w hw hm
    exact ⟨hw.cont,fun s hs => hh (hm s hs)⟩
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h ε he] with w hw
  have hl := hw 1 ⟨zero_le_one,le_rfl⟩
  rw [Prod.dist_eq] at hl
  exact lt_of_le_of_lt (le_max_right _ _) hl

/-- Four successive strong lifts.
The two arguments u and v are opposite corners. The final point lies
above u at the initial height plus the oriented circuit time. -/
def LiftedCircuit (A : Flow M) (b : Chart M) (u v : ℝ × ℝ) (t : ℝ) : Prop :=
  let d := (A.coefficients b).time u.1 v.1 u.2 v.2
  let p := b.symm (u,t)
  (u,t) ∈ b.target ∧ (u,t+d) ∈ b.target ∧ A.act d p = b.symm (u,t+d) ∧
    ∃ q r s : M, StrongSide b A.unstable p q u (v.1,u.2) ∧
      StrongSide b A.stable q r (v.1,u.2) v ∧
      StrongSide b A.unstable r s v (u.1,v.2) ∧
      StrongSide b A.stable s (A.act d p) (u.1,v.2) u

/-- Local circulation.
Both opposite corners and the starting height vary independently.
All four lifts stay in the chart and the time added is independent
of the starting height. -/
theorem Adapted.local_circulation (hb : A.Adapted b) (hz : (z,t) ∈ b.target) :
    ∃ δ > 0, ∀ u ∈ ball z δ, ∀ v ∈ ball z δ, ∀ h ∈ ball t δ, A.LiftedCircuit b u v h := by
  let l := 𝓝 ((z,z),t)
  have hu : Tendsto (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.1) l (𝓝 z) :=
    tendsto_id.fst_nhds.fst_nhds
  have hv : Tendsto (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.1.2) l (𝓝 z) :=
    tendsto_id.fst_nhds.snd_nhds
  have ht : Tendsto (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => w.2) l (𝓝 t) :=
    tendsto_id.snd_nhds
  have hx := hv.fst_nhds.prodMk_nhds hu.snd_nhds
  have hy := hu.fst_nhds.prodMk_nhds hv.snd_nhds
  obtain ⟨h₁,hq⟩ := hb.lift_near_height hz hu hx ht
  obtain ⟨h₂,hr⟩ := hb.lift_near_height hz hx hv hq
  obtain ⟨h₃,hs⟩ := hb.lift_near_height hz hv hy hr
  obtain ⟨h₄,_⟩ := hb.lift_near_height hz hy hu hs
  have h₀ := (hu.prodMk_nhds ht).eventually (b.open_target.eventually_mem hz)
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (h₀.and (h₁.and (h₂.and (h₃.and h₄))))
  refine ⟨δ,hδ,?_⟩
  intro u hu' v hv' h ht'
  obtain ⟨h₀',hi,hj,hk,hl⟩ := hh (show ((u,v),h) ∈ ball ((z,z),t) δ from by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq]
    exact max_lt (max_lt hu' hv') ht')
  dsimp only at h₀' hi hj hk hl
  have a₁ := hi.unstable hb rfl
  have a₂ := hj.stable hb rfl
  have a₃ := hk.unstable hb rfl
  have a₄ := hl.stable hb rfl
  have he := hb.circulation a₁ a₂ a₃ a₄
  rw [b.right_inv hl.last,b.right_inv h₀'] at he
  dsimp only at he
  have e := (sub_eq_iff_eq_add'.mp he)
  have hf := hl.last
  rw [e] at hf a₄
  have hact : A.act ((A.coefficients b).time u.1 v.1 u.2 v.2) (b.symm (u,h)) =
      b.symm (u,h+(A.coefficients b).time u.1 v.1 u.2 v.2) := by
    rw [hb.2.2.2.1 _ _ h₀',hb.2.2.2.1 _ _ hf,A.add,add_comm]
  exact ⟨h₀',hf,hact,_,_,_,a₁,a₂,a₃,hact.symm ▸ a₄⟩

/-- For Lemma 11.2. Local circuits about every point.
Choose an adapted flow box before varying the rectangle and height. -/
theorem local_circuits (A : Flow M) (p : M) :
    ∃ b : Chart M, A.Adapted b ∧ p ∈ b.source ∧
      ∃ δ > 0, ∀ u ∈ ball (b p).1 δ, ∀ v ∈ ball (b p).1 δ,
        ∀ h ∈ ball (b p).2 δ, A.LiftedCircuit b u v h := by
  obtain ⟨b,hb,hp⟩ := A.hasBoxes p
  exact ⟨b,hb,hp,hb.local_circulation (b.map_source hp)⟩

end Flows.Anosov.Flow
