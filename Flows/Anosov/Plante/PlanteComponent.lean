module

public import Flows.Anosov.Plante.PlanteAction

/-! # Separation of returns to one component -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral} {p : M} {t s : ℝ} {i j k : ι}
variable {b : G.level 0 → ℝ} {x y : G.level 0} {m n : ℤ}

/-- Component preservation.
Map a connected component continuously to a connected set meeting that component. -/
theorem maps_component (hy : y ∈ connectedComponent x)
    (he : G.moveInt n y ∈ connectedComponent x) (z : G.level 0)
    (hz : z ∈ connectedComponent x) : G.moveInt n z ∈ connectedComponent x := by
  have h := (G.moveInt_continuous n).mapsTo_connectedComponent y
  rw [← connectedComponent_eq hy,← connectedComponent_eq he] at h
  exact h hz

/-- Lower bound on travel time.
A positive integer increment requires at least the time for a unit increment. -/
theorem positive_time (x : G.level 0) (hn : 0 < n) : 1/G.D ≤ G.time x.val n := by
  refine (G.time_one x.val).2.1.trans ((G.elapsed_strict x.val).le_iff_le.mp ?_)
  rw [G.time_spec,G.time_spec]
  exact_mod_cast (show (1:ℤ) ≤ n from hn)

/-- Separation of corrected times.
Evaluate the time difference at a maximum of the primitive on the component. -/
theorem Primitive.gap (hb : G.Primitive b) (hn : G.moveInt n x ∈ connectedComponent x)
    (hm : G.moveInt m x ∈ connectedComponent x) (hlt : n < m) :
    1/G.D ≤ G.cost b m x - G.cost b n x := by
  let := isCompact_iff_compactSpace.mp (G.level_compact 0)
  obtain ⟨z,hz,hmax⟩ := (isClosed_connectedComponent (x := x)).isCompact.exists_isMaxOn
    connectedComponent_nonempty hb.continuous.continuousOn
  have he : G.moveInt (m-n) (G.moveInt n x) = G.moveInt m x := by
    apply Subtype.ext
    simp only [moveInt,G.move_add,Int.cast_sub,sub_add_cancel]
  have ht := maps_component (n := m-n) hn (by rw [he]; exact hm) z hz
  have h := (hb.constant (m-n)).apply_eq_of_isPreconnected isPreconnected_connectedComponent hn hz
  have ha := cost_add (b := b) (m-n) n x
  rw [sub_add_cancel,h] at ha
  rw [ha,add_sub_cancel_left]
  unfold cost
  linarith [positive_time z (sub_pos.mpr hlt),show b (G.moveInt (m-n) z) ≤ b z from hmax ht]

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
