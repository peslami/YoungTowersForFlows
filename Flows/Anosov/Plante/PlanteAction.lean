module

public import Flows.Anosov.Plante.PlanteTransport

/-! # A primitive on the section and corrected times -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} (G : F.Integral) {p : M} {t s : ℝ} {i j k : ι}

/-- Composition of inverse times.
Use elapsed time additivity and uniqueness. -/
theorem time_add (p : M) (u v : ℝ) :
    G.time p (u+v) = G.time p v + G.time (G.move v p) u := by
  apply (G.elapsed_strict p).injective
  rw [G.time_spec,add_comm (G.time p v),G.elapsed_add,move,G.time_spec,G.time_spec,add_comm]

/-- Continuous travel time.
Hold the prescribed increment fixed. -/
theorem time_continuous_fixed (u : ℝ) : Continuous (fun p => G.time p u) :=
  G.time_continuous.comp (f := fun p : M => (p,u)) (continuous_id.prodMk continuous_const)

/-- Primitive on the section.
Require the local differences of the original clocks. -/
def Primitive (b : G.level 0 → ℝ) :=
  ∀ (x : G.level 0) (i : ι), x.val ∈ F.U i → ∀ᶠ y in 𝓝 x,
    b y - b x = (F.box i).clock y.val - (F.box i).clock x.val

variable {G} {b : G.level 0 → ℝ}

/-- Continuity of a primitive.
Work with the original clock in a patch. -/
theorem Primitive.continuous (hb : G.Primitive b) : Continuous b := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i,hi⟩ := F.covers x.val
  have hc : ContinuousAt (fun y : G.level 0 => (F.box i).clock y.val) x :=
    ((F.box i).clock_continuous (F.source hi)).comp continuous_subtype_val.continuousAt
  apply ((hc.sub (continuousAt_const (y := (F.box i).clock x.val))).add (continuousAt_const (y := b x))).congr
  filter_upwards [hb x i hi] with y hy
  exact (sub_eq_iff_eq_add.mp hy).symm

variable (G) in
/-- Corrected return time.
Subtract the increment of the primitive from the travel time. -/
def cost (b : G.level 0 → ℝ) (n : ℤ) (x : G.level 0) :=
  G.time x.val n + b x - b (G.moveInt n x)

/-- Local constancy of corrected times.
Use variable time transport at a fixed integer increment. -/
theorem Primitive.constant (hb : G.Primitive b) (n : ℤ) : IsLocallyConstant (G.cost b n) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨i,hi⟩ := F.covers x.val
  obtain ⟨j,hj⟩ := F.covers (G.moveInt n x).val
  have hd : A.act (G.time x.val n) x.val ∈ F.U j := hj
  have ht := F.transport (G.time_continuous_fixed n).continuousAt hi hd
  filter_upwards [(continuous_subtype_val.tendsto x).eventually ht,hb x i hi,
    ((G.moveInt_continuous n).tendsto x).eventually (hb _ j hj)] with y hy hi' hj'
  change (F.box j).clock (G.moveInt n y).val - (F.box j).clock (G.moveInt n x).val =
    (F.box i).clock y.val - (F.box i).clock x.val + (G.time y.val n-G.time x.val n) at hy
  unfold cost
  linarith

/-- Additivity of corrected times.
Cancel the two primitive values at the intermediate point. -/
theorem cost_add (n m : ℤ) (x : G.level 0) :
    G.cost b (n+m) x = G.cost b m x + G.cost b n (G.moveInt m x) := by
  have he : G.moveInt (n+m) x = G.moveInt n (G.moveInt m x) := by
    apply Subtype.ext
    simp only [moveInt,Int.cast_add,G.move_add]
  unfold cost
  rw [he,Int.cast_add,G.time_add]
  change G.time x.val m + G.time (G.moveInt m x).val n + b x - _ = _
  ring

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
