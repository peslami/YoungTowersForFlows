module

public import Flows.Anosov.Plante.PlanteLocal

/-! # A primitive on the section obstructs mixing -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral} {p : M} {t s : ℝ} {i j k : ι}
variable {b : G.level 0 → ℝ} {x : G.level 0}

/-- Approximation of long returns.
Project returns near one point and use continuity to bound all endpoint corrections. -/
theorem Primitive.tail (hb : G.Primitive b) (ht : A.TopMixing) (x : G.level 0)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ t in atTop, ∃ n : ℤ,
      G.moveInt n x ∈ connectedComponent x ∧ |G.cost b n x-t| < ε := by
  obtain ⟨i,hi⟩ := F.covers x.val
  let f := fun y => G.shift x i y - b (G.project hi y)
  have hc : ContinuousAt f x.val :=
    (G.shift_continuous x hi).sub (hb.continuous.continuousAt.comp (G.project_continuous hi hi))
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp (inter_mem ((F.openU i).mem_nhds hi)
    (hc (ball_mem_nhds _ (half_pos he))))
  have hn : (ball x.val r).Nonempty := ⟨_,mem_ball_self hr⟩
  obtain ⟨T,hT⟩ := ht _ _ isOpen_ball hn isOpen_ball hn
  filter_upwards [eventually_ge_atTop T] with t h
  obtain ⟨p,hp,hq⟩ := hT t h
  obtain ⟨n,hn,hs⟩ := G.project_passage hi (hU hp).1 (hU hq).1
  have h1 := G.project_component hi (hU hp).1
  have h2 := G.project_component hi (hU hq).1
  refine ⟨n,maps_component h1 (by rw [hn]; exact h2) x mem_connectedComponent,?_⟩
  have hc' := (hb.constant n).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent mem_connectedComponent h1
  rw [hc',cost,hn,hs]
  have h₁ := (dist_triangle_right (f (A.act t p)) (f p) (f x.val)).trans_lt
    ((add_lt_add (mem_ball.mp (hU hq).2) (mem_ball.mp (hU hp).2)).trans_eq (add_halves ε))
  rw [Real.dist_eq] at h₁
  convert h₁ using 2
  unfold f
  ring

/-- Obstruction from a primitive.
Approximation of two long times a half gap apart contradicts separation. -/
theorem Primitive.obstruction (hb : G.Primitive b) : ¬ A.TopMixing := by
  intro ht
  let := A.connected
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨x,hx,_⟩ := G.reaches p
  let a := 1/G.D
  have ha : 0 < a := one_div_pos.mpr (zero_lt_one.trans_le G.lower)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hb.tail ht ⟨x,hx⟩ (show 0 < a/8 by linarith))
  obtain ⟨n,hn,h₁⟩ := hT T le_rfl
  obtain ⟨m,hm,h₂⟩ := hT (T+a/2) (by linarith)
  rw [abs_lt] at h₁ h₂
  rcases lt_trichotomy n m with h|rfl|h
  · linarith [hb.gap hn hm h]
  · linarith
  · linarith [hb.gap hm hn h]

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
