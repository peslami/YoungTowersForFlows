module

public import Flows.Anosov.Sections.SectionWholeStable
public import Flows.Anosov.Passages.PassageLabels

/-! # Continuation through a nearby projection -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}

open Passage
section
variable {J : Set ℝ} {x y u w t ε : ℝ}

/-- Continuation by projection at one fixed time.
The entire initial interval lies in the domain of the flight.
Its first arrival coordinate is constant by the diagonal derivative.
Subtracting the final height gives the actual times of the disk visits. -/
theorem continuation_of_flight (hb : A.Adapted b) (hc : Convex ℝ J) (hy : y ∈ J)
    (hw : ((u,w),(0:ℝ)) ∈ b.target)
    (ht : A.act t (disk b (x,y)) = disk b (u,w))
    (hd : ∀ v ∈ J, ((x,v),(0:ℝ)) ∈ domain A b b t)
    (he : ∀ v ∈ J, |(b (A.act t (disk b (x,v)))).2| ≤ ε) :
    ∃ τ Y, A.Continuation b J x y u w t ε τ Y := by
  let F := flight A b b t
  let f := fun v : ℝ => ((x,v),(0:ℝ))
  let S := (({x} : Set ℝ) ×ˢ J) ×ˢ ({0} : Set ℝ)
  have hs : Convex ℝ S := ((convex_singleton x).prod hc).prod (convex_singleton 0)
  have hm : S ⊆ domain A b b t := by
    rintro ⟨⟨a,v⟩,s⟩ ⟨⟨ha,hv⟩,hs'⟩
    change a = x at ha
    change s = 0 at hs'
    subst a s
    exact hd v hv
  have hi (v) (hv : v ∈ J) : f v ∈ S := ⟨⟨rfl,hv⟩,rfl⟩
  have hf : ContinuousOn (F ∘ f) J := by
    intro v hv
    exact ((flight_diff hb hb (hd v hv)).continuousAt.comp (f := f)
      (show ContinuousAt f v by unfold f; fun_prop)).continuousWithinAt
  have h₀ : F (f y) = ((u,w),(0:ℝ)) := by
    change b (A.act t (disk b (x,y))) = _
    rw [ht]
    exact b.right_inv hw
  refine ⟨fun v => t - (F (f v)).2,fun v => (F (f v)).1.2,
    continuousOn_const.sub hf.snd,hf.fst.snd,by simp [h₀],?_,?_⟩
  · intro v hv
    rw [sub_right_comm,sub_self,zero_sub,abs_neg]
    exact he v hv
  intro v hv
  have hx : (F (f v)).1.1 = u :=
    ((labels hb hb hs hm (hi v hv) (hi y hy)).1 rfl).trans
      (congrArg (fun z : Coordinates => z.1.1) h₀)
  have hq : A.act t (disk b (x,v)) ∈ b.source := (hd v hv).2
  have h₁ : (F (f v)).1 = (u,(F (f v)).1.2) := Prod.ext hx rfl
  have h₂ : A.act (F (f v)).2 (disk b (F (f v)).1) = A.act t (disk b (x,v)) :=
    (hb.2.2.2.1 _ _ (b.map_source hq)).symm.trans (b.left_inv hq)
  rw [sub_eq_neg_add,← A.add,← h₂,A.add,neg_add_cancel,A.zero,h₁]

end

/-- Stable lift from the central horizontal axis.
For a short radius the time shift and the distance after all forward
times are uniformly small. The stable coordinate can vary on both sides. -/
theorem stable_align (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 0, ∃ z : ℝ, |z| < e ∧
      ∀ t : ℝ, 0 ≤ t → dist (A.act t (A.fromCenter b (v.1,0)))
        (A.act z (A.act t (disk b v))) < e := by
  let u := fun v : ℝ × ℝ => (v.1,(0:ℝ))
  have hu : Tendsto u (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  have hz : Tendsto (fun _ => (0:ℝ × ℝ)) (𝓝 (0:ℝ × ℝ)) (𝓝 0) := tendsto_const_nhds
  have ht : Tendsto (fun _ => (0:ℝ)) (𝓝 (0:ℝ × ℝ)) (𝓝 0) := tendsto_const_nhds
  have h := hb.advance_limit h₀ hu tendsto_id (hb.advance_limit h₀ hz hu ht)
  obtain ⟨D,d,hD,hd,hl⟩ := two_lifts hb h₀
  obtain ⟨K,c,hK,hc,hk⟩ := Plante.rates A
  have hdist : Tendsto (fun v : ℝ × ℝ => K * (D * ‖v-u v‖)) (𝓝 0) (𝓝 0) := by
    simpa using (((tendsto_id.sub hu).norm.const_mul D).const_mul K)
  filter_upwards [h (ball_mem_nhds _ he),hu (ball_mem_nhds _ hd),ball_mem_nhds _ hd,
    hdist (gt_mem_nhds he)] with v hv hm hn hh
  obtain ⟨_,hi,_,_,hv'⟩ := hl (u v) hm v hn
  let a := A.advance b 0 (u v) 0
  let z := A.advance b (u v) v a
  change z ∈ ball (0:ℝ) e at hv
  refine ⟨z,by simpa only [mem_ball,Real.dist_eq,sub_zero] using hv,?_⟩
  intro t ht'
  obtain ⟨γ,hγ,h₁,h₂,hg⟩ := Relative.speed_arc hb hi hv' (show v.1 = (u v).1 from rfl)
  have hq := hγ.distance (hk t ht').1 (by positivity) hg
  rw [h₁,h₂,hb.2.2.2.1 _ _ hi.last,A.add,add_comm t,← A.add] at hq
  have hK' : K * exp (-c*t) ≤ K :=
    mul_le_of_le_one_right hK.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht'))
  exact hq.trans_lt ((mul_le_mul_of_nonneg_right hK' (by positivity : 0 ≤ D * ‖v-u v‖)).trans_lt hh)


/-- All arrival points lie in one chart.
The error can be chosen before the time. No upper bound on the elapsed
time is needed. The initial and terminal labels belong to the outer square. -/
theorem flight_near (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a > 0, ∀ r : ℝ, 0 < r → r ≤ a →
      ∀ v ∈ closedBall (0:ℝ × ℝ) (2*r), ∀ t : ℝ, 0 ≤ t →
      A.act t (disk b v) ∈ diskSquare b r →
      ∀ w ∈ closedBall (0:ℝ × ℝ) (2*r), w.1 = v.1 →
        (w,(0:ℝ)) ∈ b.target ∧ A.act t (disk b w) ∈ b.source ∧
        |(b (A.act t (disk b w))).2| ≤ ε := by
  let p := disk b 0
  have hp : p ∈ b.source := b.map_target h₀
  have ht : (b p).2 = 0 := congrArg Prod.snd (b.right_inv h₀)
  have hn : ∀ᶠ y in 𝓝 p, y ∈ b.source ∧ |(b y).2| ≤ ε :=
    (eventually_mem_set.mpr (b.open_source.mem_nhds hp)).and
      (((b.continuousAt hp).snd.abs.eventually
        (gt_mem_nhds (show |(b p).2| < ε by rwa [ht,abs_zero]))).mono (fun _ h => le_of_lt h))
  have ha : Tendsto (Function.uncurry A.act) (𝓝 ((0:ℝ),p)) (𝓝 p) := by
    simpa only [Function.uncurry_apply_pair,A.zero] using
      (A.joint.tendsto ((0:ℝ),p))
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (ha.eventually hn)

  obtain ⟨B,a,hB,ha',hball⟩ := return_to_ball hb h₀
  have he : 0 < d/2 := by positivity
  have hm : ∀ᶠ w : ℝ × ℝ in 𝓝 0, (w,(0:ℝ)) ∈ b.target :=
    (show ContinuousAt (fun w : ℝ × ℝ => (w,(0:ℝ))) 0 by fun_prop)
      (b.open_target.mem_nhds h₀)
  obtain ⟨e,he',hw⟩ := Metric.mem_nhds_iff.mp ((stable_align hb h₀ he).and hm)
  refine ⟨min a (min (e/4) (d/(2*B))),by positivity,?_⟩
  intro r hr hr' v hv t ht' hret w hw' hx
  obtain ⟨hr₁,hr₂,hr₃⟩ := (show r ≤ a ∧ r ≤ e/4 ∧ r ≤ d/(2*B) by simpa only [le_min_iff] using hr')
  obtain ⟨⟨z,hz,hq⟩,h₁⟩ := hw (show w ∈ ball 0 e from mem_ball.mpr
    ((mem_closedBall.mp hw').trans_lt (by linarith)))
  refine ⟨h₁,?_⟩
  have hv' := mem_closedBall.mp (hball r hr hr₁ v hv t ht' hret)
  have h₂ := hq t ht'
  rw [hx,dist_comm] at h₂
  have h₃ : dist (A.act z (A.act t (disk b w))) p < d :=
    (dist_triangle _ (A.act t (A.fromCenter b (v.1,0))) _).trans_lt
      ((add_lt_add_of_lt_of_le h₂ hv').trans_le (by linarith [(le_div_iff₀ (by positivity : 0 < 2*B)).mp hr₃]))
  have h₄ := h (show (-z,A.act z (A.act t (disk b w))) ∈ ball ((0:ℝ),p) d by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_neg]
    exact ⟨by linarith,h₃⟩)
  change A.act (-z) (A.act z (A.act t (disk b w))) ∈ b.source ∧
    |(b (A.act (-z) (A.act z (A.act t (disk b w))))).2| ≤ ε at h₄
  rw [A.add (-z),neg_add_cancel,A.zero] at h₄
  exact h₄

end Flows.Anosov.Flow
