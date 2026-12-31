module

public import Flows.Anosov.Plante.PlantePeriod

/-! # Period group obstruction to mixing -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Flow.Plante.ClockAtlas
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    (F : ClockAtlas A ι) {p : M} {t s : ℝ} {i j k : ι}

/-- Approximation of long times.
Use returns to a small neighborhood where clock variation is small. -/
theorem tail (ht : A.TopMixing) (i : ι) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∃ a ∈ F.periods i, |a-t| < ε := by
  obtain ⟨p,hp⟩ := (F.connected i).1
  let f := (F.box i).clock
  have hc : ContinuousAt f p := (F.box i).clock_continuous (F.source hp)
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp (inter_mem ((F.openU i).mem_nhds hp)
    (hc (ball_mem_nhds _ (half_pos he))))
  have hn : (ball p r).Nonempty := ⟨p,mem_ball_self hr⟩
  obtain ⟨T,hT⟩ := ht _ _ isOpen_ball hn isOpen_ball hn
  filter_upwards [eventually_ge_atTop T] with t ht
  obtain ⟨x,hx,hy⟩ := hT t ht
  have h := F.passage (hU hx).1 (hU hy).1
  refine ⟨_,h.reverse,?_⟩
  have h₁ := (dist_triangle_right (f x) (f (A.act t x)) (f p)).trans_lt
    ((add_lt_add (mem_ball.mp (hU hx).2) (mem_ball.mp (hU hy).2)).trans_eq (add_halves ε))
  rw [Real.dist_eq] at h₁
  convert h₁ using 2
  unfold f
  ring

/-- Density of periods.
Take differences to remove the lower bound on elapsed time. -/
theorem dense (ht : A.TopMixing) (i : ι) : Dense (F.periods i : Set ℝ) := by
  refine Metric.dense_iff.mpr ?_
  intro x ε he
  obtain ⟨T,hT⟩ := eventually_atTop.mp (F.tail ht i (half_pos he))
  let t := max T (T-x)
  obtain ⟨a,ha,ha'⟩ := hT t (le_max_left _ _)
  obtain ⟨b,hb,hb'⟩ := hT (t+x) (by unfold t; linarith [le_max_right T (T-x)])
  refine ⟨b-a,?_,(F.periods i).sub_mem hb ha⟩
  rw [mem_ball,Real.dist_eq,abs_lt]
  rw [abs_lt] at ha' hb'
  constructor <;> linarith

/-- Small positive periods.
Use density on an interval adjacent to zero. -/
theorem no_gap (ht : A.TopMixing) (i : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ F.periods i, 0 < a ∧ a < ε := by
  obtain ⟨x,hx,hm⟩ := Metric.dense_iff.mp (F.dense ht i) (ε/2) _ (half_pos hε)
  rw [mem_ball,Real.dist_eq,abs_lt] at hx
  exact ⟨x,hm,by linarith,by linarith⟩

/-- Lattice obstruction.
A common period lattice excludes small positive periods. -/
theorem obstruction {d : ℝ} (hd : 0 < d)
    (h : ∀ a ∈ F.periods i, ∃ n : ℤ, a = n*d) : ¬ A.TopMixing := by
  intro ht
  obtain ⟨a,ha,h₁,h₂⟩ := F.no_gap ht i hd
  obtain ⟨n,rfl⟩ := h _ ha
  have hn : (0:ℝ) < n := pos_of_mul_pos_left h₁ hd.le
  have hm : 1 ≤ n := by exact_mod_cast (show (0:ℤ) < n by exact_mod_cast hn)
  exact (not_lt.mpr (le_mul_of_one_le_left hd.le (by exact_mod_cast hm))) h₂

end Flows.Anosov.Flow.Plante.ClockAtlas
