module

public import ErgodicTheory.NaturalExtension.PastMeasure

/-! # Cylinder masses at every future

We compute one more coordinate by integrating the next strip measure
on a prefix. This proves the cylinder formula, including when there are
infinitely many branches.
-/

@[expose] public section
open MeasureTheory Set PiNat Preorder ProbabilityTheory
open scoped ENNReal

namespace Flows.Framework.Past
variable {ι X Y : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  {B : BranchData X Y ι} {q : ι → X → ℝ}

/-- One-step cylinder formula. The initial symbol can
be chosen arbitrarily because the transition maps discard it. -/
theorem cylinder_step (x : X) (j : ι) [∀ n, IsMarkovKernel (next B q x n)]
    (u : ℕ → ι) (n : ℕ) :
    let μ := Kernel.trajMeasure (X := fun _ => ι) (Measure.dirac j) (next B q x)
    μ (tail ⁻¹' cylinder u (n+1)) = μ (tail ⁻¹' cylinder u n) *
      ENNReal.ofReal (q (u n) (B.back (pastWord u n) x)) := by
  intro μ
  let S := {w | prefixList n w = pastWord u n}
  have hs : MeasurableSet S := (Set.to_countable S).measurableSet
  have hi := measurableSet_singleton (u n)
  have e : (frestrictLe n) ⁻¹' S = tail ⁻¹' cylinder u n :=
    Set.ext fun z => prefix_iff n u z
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => ι) (κ := next B q x) (μ₀ := Measure.dirac j) (a := n)
  have hm := congrArg (fun m : Measure ((↥(Finset.Iic n) → ι) × ι) => m (S ×ˢ {u n})) h
  rw [Measure.compProd_apply_prod hs hi, Measure.map_apply
    ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n+1))) (hs.prod hi)] at hm
  rw [← prefix_succ n u]
  refine hm.symm.trans ?_
  let c := ENNReal.ofReal (q (u n) (B.back (pastWord u n) x))
  calc
    _ = ∫⁻ _ in S, c ∂(μ.map (frestrictLe n)) :=
      setLIntegral_congr_fun hs fun z hz => next_cylinder x n u z hz
    _ = _ := by
      rw [setLIntegral_const, Measure.map_apply (measurable_frestrictLe n) hs, e, mul_comm]

/-- Existence of the cylinder measures. The construction
requires only strict positivity and normalization of the branch weights.
Measurability in the starting future is proved separately. -/
theorem exists_cylinderMass [Nonempty ι] (B : BranchData X Y ι)
    (hq : ∀ i x, 0 < q i x) (hn : ∀ x, ∑' i, ENNReal.ofReal (q i x) = 1) :
    ∃ K : X → Measure (ℕ → ι), CylinderMass B q K := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  let h : ∀ (x : X) n, IsMarkovKernel (next B q x n) :=
    fun x n => ⟨fun z => ⟨stripMeasure_mass hn _⟩⟩
  let μ (x : X) := Kernel.trajMeasure (X := fun _ => ι) (Measure.dirac j) (next B q x)
  refine ⟨fun x => (μ x).map tail, ?_⟩
  intro x u n
  rw [Measure.map_apply measurable_tail (measurable_cylinder u n)]
  induction n with
  | zero =>
    have hz : pastWord u 0 = [] := rfl
    rw [cylinder_zero, preimage_univ, hz, weight, ENNReal.ofReal_one]
    exact measure_univ
  | succ n ih =>
    have hs := cylinder_step (B := B) (q := q) x j u n
    refine hs.trans ?_
    change μ x (tail ⁻¹' cylinder u n) * _ = _
    rw [ih, weight_succ, ENNReal.ofReal_mul (weight_pos B q hq _ _).le]

end Flows.Framework.Past
