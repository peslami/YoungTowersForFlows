module

public import Flows.Framework.Suspension.ContinuousVersion
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # Measurable families of continuous representatives

Test membership in a closed set by measuring the points near the
center whose values lie near the set. Only measures of sections of
measurable sets enter this test. Neither the Hölder constants nor the
exceptional sets need to depend measurably on the parameter.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
namespace Flows.Framework.Representative
variable {X E : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace E]
    {ν : Measure X} [ν.IsOpenPosMeasure] {U : X → E} {A α : ℝ}
open Metric

/-- Local test set. For a fixed center and radius
both the argument and the value are restricted. -/
def near (U : X → E) (s : Set E) (x : X) (r : ℝ) : Set X :=
  ball x r ∩ U ⁻¹' thickening r s

/-- Detection of a closed set. The measures in the
test are unchanged when the original function is replaced by its
continuous representative. -/
theorem detect {V : X → E} (hv : Continuous V) (he : V =ᵐ[ν] U)
    {s : Set E} (hs : IsClosed s) (x : X) :
    V x ∈ s ↔ ∀ n : ℕ, 0 < ν (near U s x (1/(n+1))) := by
  have hm (r : ℝ) : ν (near U s x r) = ν (near V s x r) := by
    apply measure_congr
    filter_upwards [he] with y hy
    simp only [near,mem_inter_iff,mem_preimage,hy]
  simp_rw [hm]
  constructor
  · intro hx n
    have hn : 0 < 1/((n : ℝ)+1) := by positivity
    apply ν.measure_pos_of_mem_nhds (x := x)
    exact inter_mem (ball_mem_nhds x hn) (hv.continuousAt
      (isOpen_thickening.mem_nhds (mem_thickening_iff.mpr
        ⟨V x,hx,by simpa using hn⟩)))
  · intro h
    rw [← hs.closure_eq, Metric.mem_closure_iff]
    intro ε heps
    have hp : 0 < ε/2 := half_pos heps
    obtain ⟨δ,hd,ht⟩ := continuousAt_iff.mp (hv.continuousAt (x := x)) (ε/2) hp
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min hd hp)
    obtain ⟨y,hy,hv'⟩ := nonempty_of_measure_ne_zero (h n).ne'
    obtain ⟨z,hz,hu⟩ := mem_thickening_iff.mp hv'
    have hc := ht ((mem_ball.mp hy).trans (lt_min_iff.mp hn).1)
    refine ⟨z,hz,(dist_triangle _ (V y) _).trans_lt ?_⟩
    rw [dist_comm (V x)]
    exact (add_lt_add hc (hu.trans (lt_min_iff.mp hn).2)).trans_eq (add_halves _)

variable {P : Type*} [MeasurableSpace P] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSpace E] [BorelSpace E] [SFinite ν]

/-- Joint measurability from sectionwise agreement.
For each parameter the original values need only agree almost
everywhere with the specified continuous function. -/
theorem joint {f g : P → X → E} (hf : Measurable (Function.uncurry f))
    (hg : ∀ p, Continuous (g p)) (he : ∀ p, g p =ᵐ[ν] f p) :
    Measurable (Function.uncurry g) := by
  apply measurable_of_isClosed
  intro s hs
  have h (r : ℝ) : Measurable fun a : P × X => ν (near (f a.1) s a.2 r) := by
    let B : Set ((P × X) × X) :=
      {a | dist a.2 a.1.2 < r} ∩ {a | f a.1.1 a.2 ∈ thickening r s}
    have hb : MeasurableSet B :=
      (measurableSet_lt (measurable_snd.dist (measurable_snd.comp measurable_fst))
        measurable_const).inter ((hf.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
          isOpen_thickening.measurableSet)
    exact measurable_measure_prodMk_left hb
  have hset : Function.uncurry g ⁻¹' s =
      ⋂ n : ℕ, {a : P × X | 0 < ν (near (f a.1) s a.2 (1/(n+1)))} := by
    ext a
    rw [mem_iInter]
    exact detect (hg a.1) (he a.1) hs a.2
  rw [hset]
  exact MeasurableSet.iInter fun n => measurableSet_lt measurable_const (h _)

/-- Lemma 2.7 (Measurable family). The constants and positive
exponents may vary with the parameter. The result holds in every
complete metric target with its Borel measurable space. -/
theorem family [CompleteSpace E] {f : P → X → E} (hf : Measurable (Function.uncurry f))
    {K β : P → ℝ} (ha : ∀ p, 0 < β p)
    (h : ∀ p, ∀ᵐ z ∂ν.prod ν, dist (f p z.1) (f p z.2) ≤ K p * dist z.1 z.2 ^ β p) :
    ∃ g : P → X → E, Measurable (Function.uncurry g) ∧ ∀ p,
      Continuous (g p) ∧ g p =ᵐ[ν] f p ∧
      ∀ x y, dist (g p x) (g p y) ≤ K p * dist x y ^ β p := by
  choose g hg he hb using fun p => exists_version (ha p) (h p)
  exact ⟨g,joint hf hg he,fun p => ⟨hg p,he p,hb p⟩⟩

end Flows.Framework.Representative
