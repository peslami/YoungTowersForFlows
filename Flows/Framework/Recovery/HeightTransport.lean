module

public import Flows.Framework.Recovery.JointObservation

/-! # Transport of height densities through unstable returns -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}

/-- Transported density.
Read the density at the preceding base point. The height at
that point is the current height plus the elapsed return sum. -/
def transported (U : X × (ℕ → ι) → ℝ → ℝ) (n : ℕ)
    (p : X × (ℕ → ι)) (s : ℝ) :=
  U ((backward T.B)^[n] p) (s + elapsed tail V.previousTime n p.2)

/-- Joint measurability of transport.
The inverse return and the elapsed sum are measurable. -/
theorem measurable_transport (hm : Measurable (uncurry U)) (n : ℕ) :
    Measurable (uncurry (V.transported U n)) :=
  hm.comp (((V.E.inverse_preserves.iterate n).measurable.comp measurable_fst).prodMk
    (measurable_snd.add ((measurable_elapsed measurable_tail V.measurable_previousTime n).comp
      (measurable_snd.comp measurable_fst))))

/-- Additional return.
Separate the first term of the backward clock. -/
theorem transported_succ (U : X × (ℕ → ι) → ℝ → ℝ) (n : ℕ)
    (p : X × (ℕ → ι)) (s : ℝ) :
    V.transported U (n+1) p s =
      V.transported U n (backward T.B p) (s + V.previousTime p.2) := by
  simp only [transported,iterate_succ_apply,elapsed,add_assoc,backward]

/-- Change of unstable origin.
On the full set of coded pasts the preceding origin flows
to the current one in exactly the preceding return time. -/
theorem previous_origin (p : X × (ℕ → ι)) (hp : p.2 ∈ V.good) :
    ψ.act (V.previousTime p.2) (T.u ((backward T.B p).1,V.π (backward T.B p).2)) =
      T.u (p.1,V.π p.2) := by
  have he := T.returnU (p.2 0) _ (T.strips.inside (p.2 0) p.1) (V.π (tail p.2))
  rw [T.strips.right,← V.code _ hp] at he
  exact he

/-- Observation after one return.
Translate Lebesgue measure at fixed base point and then use
invariance of the joint measure under the inverse return. -/
theorem joint_return (hm : Measurable (uncurry U)) (t : ℝ) (hg : Measurable g) :
    V.jointObservation (fun p s => U (backward T.B p) (s+V.previousTime p.2)) t g =
      V.jointObservation U t g := by
  let H (p : X × (ℕ → ι)) (s : ℝ) := U p s * g (ψ.act (t+s) (T.u (p.1,V.π p.2)))
  have hH : Measurable (uncurry H) :=
    hm.mul (hg.comp (ψ.measurable.comp ((measurable_const.add measurable_snd).prodMk
      (T.unstable_origin.comp ((measurable_fst.comp measurable_fst).prodMk
        (V.measurable.comp (measurable_snd.comp measurable_fst)))))))
  have he := integral_map_of_stronglyMeasurable (μ := V.E.m)
    V.E.inverse_preserves.measurable (hH.stronglyMeasurable.integral_prod_right' (ν := volume))
  rw [V.E.inverse_preserves.map_eq] at he
  refine Eq.trans (integral_congr_ae ?_) he.symm
  have hs : MeasurePreserving Prod.snd V.E.m V.E.m.snd := ⟨measurable_snd,rfl⟩
  filter_upwards [hs.quasiMeasurePreserving.ae V.full] with p hp
  change (∫ s, U (backward T.B p) (s+V.previousTime p.2) *
    g (ψ.act (t+s) (T.u (p.1,V.π p.2)))) = ∫ s, H (backward T.B p) s
  rw [← integral_add_right_eq_self (H (backward T.B p)) (V.previousTime p.2)]
  simp only [H,ψ.add,V.previous_origin p hp]

/-- Observation at arbitrary return depth.
Every iterate uses the same signed observation time. -/
theorem joint_transport (hm : Measurable (uncurry U)) (n : ℕ) (t : ℝ) (hg : Measurable g) :
    V.jointObservation (V.transported U n) t g = V.jointObservation U t g := by
  induction n with
  | zero =>
    have he : V.transported U 0 = U := by funext p s; simp [transported,elapsed]
    rw [he]
  | succ n ih =>
    rw [show V.transported U (n+1) = _ from funext fun p => funext (V.transported_succ U n p)]
    exact (V.joint_return (V.measurable_transport hm n) t hg).trans ih

end
end Flows.Framework.YoungStructure.Realization
