import Billiard3D.Setting.BilliardMeasure

/-! # Representatives in the periodic cell -/

open Set Filter Topology MeasureTheory Metric Billiard3D Billiard3D.Table
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Volume
local notation "Ω" => E3 × E3

/-- Representative in the half-open free cell. -/
def reduce (x : Ω) : Ω :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm fun i => Int.fract (x.1 i),x.2)

/-- Reduce periodic. -/
theorem reduce_periodic (v : Fin 3 → ℤ) (x : Ω) : reduce (tshift v x) = reduce x := by
  refine Prod.ext ?_ rfl
  ext i
  exact Int.fract_add_intCast (x.1 i) (v i)

/-- Measurable reduce. -/
theorem measurable_reduce : Measurable reduce := by
  unfold reduce
  refine Measurable.prodMk ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i => ?_)) measurable_snd
  change Measurable (fun x : Ω => Int.fract (x.1 i))
  have hm : Measurable (fun x : Ω => x.1 i) := by fun_prop
  exact hm.sub ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
    (Int.floor_mono.measurable.comp hm))

/-- Reduce shift. -/
theorem reduce_shift (x : Ω) : ∃ v, reduce x = tshift v x := by
  refine ⟨fun i => -⌊x.1 i⌋,Prod.ext ?_ rfl⟩
  ext i
  change Int.fract (x.1 i) = x.1 i + ((-⌊x.1 i⌋ : ℤ) : ℝ)
  simp [Int.fract,sub_eq_add_neg]

/-- Flight. -/
def flight (x : Ω) (s : ℝ) := reduce (flow0 s x)

/-- Measurable flight. -/
theorem measurable_flight : Measurable (Function.uncurry flight) := by
  apply measurable_reduce.comp (f := fun p : Ω × ℝ => flow0 p.2 p.1)
  unfold flow0
  fun_prop

end Flows.Billiards3D.Volume
