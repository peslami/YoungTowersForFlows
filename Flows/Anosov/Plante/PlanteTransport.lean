module

public import Flows.Anosov.Plante.PlanteGlobalSection

/-! # Transport of the original clocks -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Flow.Plante.ClockAtlas
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    (F : ClockAtlas A ι) {p : M} {t s : ℝ} {i j k : ι}

/-- Transport at a fixed time.
Require preservation of local reading differences around the initial point. -/
def transports (i : ι) (p : M) (t : ℝ) : Prop :=
  ∀ j, A.act t p ∈ F.U j → ∀ᶠ q in 𝓝 p,
    (F.box j).clock (A.act t q) - (F.box j).clock (A.act t p) =
      (F.box i).clock q - (F.box i).clock p

/-- Final patch independence.
Use local constancy of the differences of readings on overlaps. -/
theorem transport_at (hj : A.act t p ∈ F.U j) :
    F.transports i p t ↔ ∀ᶠ q in 𝓝 p,
      (F.box j).clock (A.act t q) - (F.box j).clock (A.act t p) =
        (F.box i).clock q - (F.box i).clock p := by
  refine ⟨fun h => h j hj,fun h k hk => ?_⟩
  have hc := (A.spatial t).continuous.tendsto p
  filter_upwards [h,hc.eventually ((F.box j).clock_difference (F.box k)
    (F.source hj) (F.source hk))] with q hq he
  linarith

/-- Persistence near the final time.
Shift the target readings by the same short interval. -/
theorem transport_near (hj : A.act t p ∈ F.U j) :
    ∀ᶠ s in 𝓝 t, ∀ᶠ q in 𝓝 p,
      (F.box j).clock (A.act s q) = (F.box j).clock (A.act t q) + (s-t) := by
  have hc : ContinuousAt (fun z : ℝ × M => (A.act t z.2,z.1-t)) (t,p) :=
    (((A.spatial t).continuous.comp continuous_snd).prodMk
      (continuous_fst.sub (continuous_const (y := t)))).continuousAt
  have he : ∀ᶠ z : ℝ × M in 𝓝 (t,p),
      (F.box j).clock (A.act z.1 z.2) = (F.box j).clock (A.act t z.2) + (z.1-t) := by
    have hh := hc.tendsto
    rw [show (A.act t (t,p).2,(t,p).1-t) =
        (A.act t p,0) by simp] at hh
    filter_upwards [hh.eventually ((F.box j).clock_shift (F.source hj))] with z hz
    change (F.box j).clock (A.act (z.1-t) (A.act t z.2)) = _ at hz
    rwa [A.add,sub_add_cancel] at hz
  rw [nhds_prod_eq] at he
  exact he.curry

/-- Local constancy in time.
Compare nearby times in a common patch. -/
theorem transport_locally (i : ι) (p : M) : IsLocallyConstant (F.transports i p) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  obtain ⟨j,hj⟩ := F.covers (A.act t p)
  have hc := (A.trajectories p t).mdifferentiableAt.continuousAt
  filter_upwards [hc ((F.openU j).mem_nhds hj),F.transport_near hj] with s hs he
  rw [F.transport_at hs,F.transport_at hj]
  apply propext
  apply eventually_congr
  filter_upwards [he] with q hq
  rw [hq,he.self_of_nhds,add_sub_add_right_eq_sub]

/-- Transport at every fixed time.
Use connectedness of the time axis and the identity at zero. -/
theorem transport_fixed (hi : p ∈ F.U i) (hj : A.act t p ∈ F.U j) :
    ∀ᶠ q in 𝓝 p, (F.box j).clock (A.act t q) - (F.box j).clock (A.act t p) =
      (F.box i).clock q - (F.box i).clock p := by
  apply (F.transport_at hj).mp
  rw [(F.transport_locally i p).apply_eq_of_preconnectedSpace t 0]
  have hh : A.act 0 p ∈ F.U i := by rw [A.zero]; exact hi
  rw [F.transport_at hh]
  exact Eventually.of_forall fun q => by rw [A.zero,A.zero]

/-- Variable time transport.
Add the difference between the two travel times. -/
theorem transport {r : M → ℝ} (hr : ContinuousAt r p)
    (hi : p ∈ F.U i) (hj : A.act (r p) p ∈ F.U j) :
    ∀ᶠ q in 𝓝 p, (F.box j).clock (A.act (r q) q) - (F.box j).clock (A.act (r p) p) =
      (F.box i).clock q - (F.box i).clock p + (r q-r p) := by
  have hc : Tendsto (fun q => (A.act (r p) q,r q-r p)) (𝓝 p) (𝓝 (A.act (r p) p,0)) := by
    simpa only [sub_self] using ((A.spatial (r p)).continuous.tendsto p).prodMk_nhds
      (hr.tendsto.sub_const (r p))
  filter_upwards [F.transport_fixed hi hj,hc.eventually ((F.box j).clock_shift
    (F.source hj))] with q hq he
  change (F.box j).clock (A.act (r q-r p) (A.act (r p) q)) = _ at he
  rw [A.add,sub_add_cancel] at he
  rw [he,← hq]
  ring

end Flows.Anosov.Flow.Plante.ClockAtlas
