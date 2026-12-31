module

public import Flows.Framework.Cancellation.PairEndpoints

/-! # Iterated domination along the two endpoints -/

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
open Boxes
variable {D : Boxes.Data X Y} {Z : Set X} {W : Set (X → ℝ≥0∞)}
    {C α β b r : ℝ} {x z : X} {y v : ℕ → ι}
variable {B : Boxes.Data X (ℕ → ι)} {p : (X × X) × (ℕ → ι)}

/-- Inverse return of a pair.
The first past symbol selects the inverse branch for
both futures, and both receive the same shortened past. -/
def pairBack (T : YoungStructure ψ X Y ι) (p : (X × X) × (ℕ → ι)) :=
  ((T.B.inverse (p.2 0) p.1.1,T.B.inverse (p.2 0) p.1.2),tail p.2)

/-- Measurable inverse return.
Use the measurability of the inverse return at each endpoint. -/
theorem measurable_pairBack (T : YoungStructure ψ X Y ι) : Measurable (pairBack T) := by
  let _ := T.symbols
  let _ := T.countable
  have hm := measurable_backward T.strips.inverse
  exact (((hm.comp (measurable_pairEndpoint false)).fst.prodMk
    (hm.comp (measurable_pairEndpoint true)).fst).prodMk
      (measurable_tail.comp measurable_snd))

/-- Endpoint of the inverse return.
Projecting the pair after the return gives the inverse return
of the projected measure. -/
theorem pairBack_endpoint (T : YoungStructure ψ X Y ι)
    (n : Measure ((X × X) × (ℕ → ι))) (j : Bool) :
    (n.map (pairBack T)).map (pairEndpoint j) =
      (n.map (pairEndpoint j)).map (backward T.B) := by
  let _ := T.symbols
  let _ := T.countable
  rw [Measure.map_map (measurable_pairEndpoint j) (measurable_pairBack T),
    Measure.map_map (measurable_backward T.strips.inverse) (measurable_pairEndpoint j)]
  cases j <;> rfl

/-- Measure of continuing pairs.
Before the specified initial depth use only inverse returns.
Afterwards integrate the common transition before each return. -/
def pairEvolution (hg : Geometry T.ν V.E.m.snd Z W C α r B)
    (n : Measure ((X × X) × (ℕ → ι))) (start : ℕ) :
    ℕ → Measure ((X × X) × (ℕ → ι))
  | 0 => n
  | k+1 =>
    let q := pairEvolution hg n start k
    (if k < start then q else (q.compProd (V.pairKernel hg)).map replacedPair).map (pairBack T)

/-- Finite measures at each depth.
The common kernel has uniformly bounded mass. -/
theorem pairEvolution_finite (hg : Geometry T.ν V.E.m.snd Z W C α r B)
    (n : Measure ((X × X) × (ℕ → ι))) [IsFiniteMeasure n] (start k : ℕ) :
    IsFiniteMeasure (V.pairEvolution hg n start k) := by
  induction k with
  | zero => rw [pairEvolution]; infer_instance
  | succ k ih =>
    rw [pairEvolution]
    split <;> infer_instance

/-- Domination at arbitrary depth.
Use the same one-step growth factor in both parts of the
iteration. Each endpoint is estimated independently, so
one may start from a restriction of the original measure. -/
theorem pairEvolution_le (hg : Geometry T.ν V.E.m.snd Z W C α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    {n : Measure ((X × X) × (ℕ → ι))} [IsFiniteMeasure n] {Θ : ℝ≥0∞}
    (j : Bool) (hn : n.map (pairEndpoint j) ≤
      Θ • V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))) (start k : ℕ) :
    (V.pairEvolution hg n start k).map (pairEndpoint j) ≤
      (Θ * ENNReal.ofReal (Real.exp (H.C * ε.val * k))) •
        V.weightedBase (fun x => ENNReal.ofReal (H.w ε x)) := by
  induction k with
  | zero => simpa [pairEvolution] using hn
  | succ k ih =>
    let _ := V.pairEvolution_finite hg n start k
    rw [pairEvolution]
    rw [pairBack_endpoint,Nat.cast_succ,mul_add,mul_one,Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le,← mul_assoc]
    apply V.visit_backward H ε
    split
    · exact ih
    exact (V.replaced_endpoint hg _ j).trans
      (V.replacePast_le hg (H.measurable ε).ennreal_ofReal ih)

/-- Monotonicity in the initial measure.
Discarding part of the starting measure cannot increase
the measure of continuing pairs at any depth. -/
theorem pairEvolution_mono (hg : Geometry T.ν V.E.m.snd Z W C α r B)
    {m n : Measure ((X × X) × (ℕ → ι))} [IsFiniteMeasure m] [IsFiniteMeasure n]
    (hm : m ≤ n) (start k : ℕ) :
    V.pairEvolution hg m start k ≤ V.pairEvolution hg n start k := by
  induction k with
  | zero => simpa only [pairEvolution] using hm
  | succ k ih =>
    let _ := V.pairEvolution_finite hg m start k
    let _ := V.pairEvolution_finite hg n start k
    rw [pairEvolution,pairEvolution]
    apply Measure.map_mono _ (measurable_pairBack T)
    split
    · exact ih
    apply Measure.map_mono _ measurable_replacedPair
    apply Measure.le_iff.mpr
    intro S hs
    rw [Measure.compProd_apply hs,Measure.compProd_apply hs]
    exact lintegral_mono' ih le_rfl

/-- Second endpoint on a factor band.
Restrict the original variables before projecting away the
factor. Every subset of its upper tail retains the same
decay factor throughout the common transitions. -/
theorem pairEvolution_tail (hg : Geometry T.ν V.E.m.snd Z W C α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    {Ω : Type*} [MeasurableSpace Ω] {n : Measure Ω} [IsFiniteMeasure n]
    {q : Ω → (X × X) × (ℕ → ι)} (hq : Measurable q) {Λ : Ω → ℝ} {L γ : ℝ}
    (ht : ∀ t : ℝ, 1 ≤ t →
      (n.restrict {ω | t ≤ Λ ω}).map (pairEndpoint true ∘ q) ≤
        ENNReal.ofReal (L * t^(-2*γ)) • V.weightedBase (fun x => ENNReal.ofReal (H.w ε x)))
    {t : ℝ} (ht' : 1 ≤ t) {S : Set Ω} (hs : S ⊆ {ω | t ≤ Λ ω}) (start k : ℕ) :
    (V.pairEvolution hg ((n.restrict S).map q) start k).map (pairEndpoint true) ≤
      (ENNReal.ofReal (L * t^(-2*γ)) * ENNReal.ofReal (Real.exp (H.C * ε.val * k))) •
        V.weightedBase (fun x => ENNReal.ofReal (H.w ε x)) := by
  apply V.pairEvolution_le hg H ε
  rw [Measure.map_map (measurable_pairEndpoint true) hq]
  exact (Measure.map_mono (Measure.restrict_mono_set n hs)
    ((measurable_pairEndpoint true).comp hq)).trans (ht t ht')

end
end Flows.Framework.YoungStructure.Realization
