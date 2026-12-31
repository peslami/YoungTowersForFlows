module

public import Flows.Anosov.Plante.PlanteCompare
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # A common limit for bounded sequences of averages -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral

/-- Cesàro average.
Divide the sum of the first terms by their number. -/
def average (u : ℕ → ℝ) (n : ℕ) := (n:ℝ)⁻¹ * ∑ i ∈ range n, u i

/-- Limit of averages.
Choose one ultrafilter refining the filter at infinity. -/
def HasAverage (u : ℕ → ℝ) (x : ℝ) :=
  Tendsto (average u) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 x)

section
variable {u v : ℕ → ℝ} {x y : ℝ}

/-- Convergent sequences.
Use ordinary convergence of the Cesàro averages. -/
theorem HasAverage.of_tendsto (h : Tendsto u atTop (𝓝 x)) : HasAverage u x :=
  h.cesaro.mono_left (Ultrafilter.of_le _)

/-- Constant sequences.
Use convergence to the constant value. -/
theorem HasAverage.const (c : ℝ) : HasAverage (fun _ => c) c := HasAverage.of_tendsto tendsto_const_nhds

/-- Existence for bounded nonnegative sequences.
Use compactness of a closed interval. -/
theorem HasAverage.bounded {C : ℝ} (h : ∀ n, u n ∈ Set.Icc 0 C) :
    HasAverage u (limUnder (Ultrafilter.of (atTop : Filter ℕ)) (average u)) := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hk : Set.Icc 0 C ∈ l.map (average u) := by
    change ∀ᶠ n in (l : Filter ℕ), average u n ∈ Set.Icc 0 C
    refine Eventually.of_forall fun n => ?_
    have hc := (h 0).1.trans (h 0).2
    refine ⟨mul_nonneg (by positivity) (sum_nonneg fun i _ => (h i).1),?_⟩
    have he : ∑ i ∈ range n, u i ≤ (n:ℝ) * C := by
      simpa using sum_le_sum (s := range n) (fun i _ => (h i).2)
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans ?_
    rcases eq_or_ne n 0 with rfl|hn
    · simpa using hc
    rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hn),one_mul]
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hk
  have ht : Tendsto (average u) (l : Filter ℕ) (𝓝 z) := hz
  unfold HasAverage
  rw [ht.limUnder_eq]
  exact ht

/-- Uniqueness.
Use uniqueness of the limit along the chosen filter. -/
theorem HasAverage.unique (h : HasAverage u x) (h' : HasAverage u y) : x = y :=
  tendsto_nhds_unique h h'

/-- Additivity.
Distribute the finite sum over addition. -/
theorem HasAverage.add (h : HasAverage u x) (h' : HasAverage v y) :
    HasAverage (fun n => u n + v n) (x+y) := by
  unfold HasAverage at *
  apply (h.add h').congr
  intro n
  simp only [average,sum_add_distrib,mul_add]

/-- Scalar multiplication.
Take the scalar outside each finite sum. -/
theorem HasAverage.scale (h : HasAverage u x) (c : ℝ) :
    HasAverage (fun n => c * u n) (c*x) := by
  unfold HasAverage at *
  apply (h.const_mul c).congr
  intro n
  simp only [average,← mul_sum,mul_left_comm c]

/-- Monotonicity.
Compare every finite average. -/
theorem HasAverage.mono (h : HasAverage u x) (h' : HasAverage v y) (he : ∀ n, u n ≤ v n) : x ≤ y := by
  unfold HasAverage at *
  exact le_of_tendsto_of_tendsto h h' (Eventually.of_forall fun n =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => he i) (by positivity))

/-- Eventual comparison.
Discard a fixed initial segment whose normalized contribution vanishes. -/
theorem HasAverage.le (h : HasAverage u x) (h' : HasAverage v y) (he : ∀ᶠ n in atTop, u n ≤ v n) :
    x ≤ y := by
  let r := fun n => max (u n - v n) 0
  have hr : Tendsto r atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    exact (max_eq_right (sub_nonpos.mpr hn)).symm
  refine (h.mono (h'.add (HasAverage.of_tendsto hr)) (fun n => ?_)).trans_eq (add_zero _)
  exact sub_le_iff_le_add'.mp (le_max_left _ _)

/-- Finite sums.
Combine finitely many average identities. -/
theorem HasAverage.sum {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s, HasAverage (f i) (g i)) :
    HasAverage (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using HasAverage.const 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Shift by one.
Bound the normalized difference of the endpoint terms. -/
theorem HasAverage.next (h : HasAverage u x) {C : ℝ} (hb : ∀ n, u n ∈ Set.Icc 0 C) :
    HasAverage (fun n => u (n+1)) x := by
  let r := fun n : ℕ => (n:ℝ)⁻¹
  have hr : Tendsto r atTop (𝓝 0) := tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hf : Tendsto (fun n => r n * u n) atTop (𝓝 0) := by
    have hh : ∀ n, 0 ≤ r n := fun _ => by unfold r; positivity
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using hr.mul_const C)
      (fun n => mul_nonneg (hh n) (hb n).1)
      (fun n => mul_le_mul_of_nonneg_left (hb n).2 (hh n))
  have hz : Tendsto (fun n => r n * u n - r n * u 0) atTop (𝓝 0) := by
    simpa only [zero_mul,sub_zero] using hf.sub (hr.mul_const (u 0))
  unfold HasAverage at *
  rw [← add_zero x]
  apply (h.add (hz.mono_left (Ultrafilter.of_le _))).congr
  intro n
  have hh : ∑ i ∈ range n, u i + u n = ∑ i ∈ range n, u (i+1) + u 0 := by
    rw [← sum_range_succ,sum_range_succ']
  simp only [average,r]
  linear_combination (n:ℝ)⁻¹ * hh

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
