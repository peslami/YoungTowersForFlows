module

public import Flows.Framework.Replacement.ProfileNets
public import Flows.Framework.Replacement.InputCount

/-! # Finite approximations of tower inputs

At each tower point all the inputs use the same finite set of
origins. Thus a subsequence converging at every future and height
gives convergence at every tower point. -/

@[expose] public section
open MeasureTheory Set Filter Function Topology
open scoped ENNReal
noncomputable section
namespace Flows.Framework
open TimeMeans

/-- Second norm under a normalized measure.
A uniform bound also bounds the second norm when the
measure has mass one. -/
theorem TimeMeans.normalized_second_norm {E : Type*} [MeasurableSpace E]
    {μ : Measure E} (hμ : μ univ = 1) {f : E → ℝ} (hm : Measurable f)
    {A : ℝ} (hA : 0 ≤ A) (hb : ∀ᵐ x ∂μ, |f x| ≤ A) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ A := by
  have hu := eLpNorm_le_of_ae_bound (p := 2) hm.aestronglyMeasurable
    (hb.mono fun x hx => (Real.norm_eq_abs _).le.trans hx)
  rw [hμ,ENNReal.one_rpow,one_mul] at hu
  refine ⟨hu.trans_lt ENNReal.ofReal_lt_top,?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hu).trans_eq (ENNReal.toReal_ofReal hA)

namespace YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization) {I : Type*} {L B γ : ℝ}

/-- Uniform second norm of the tower inputs.
The number of possible origins depends only on the support
window and the lower roof bound. -/
theorem towerInput_lp (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : X → ℝ → ℝ) (B : ℝ), 0 ≤ B →
      Measurable (uncurry v) → (∀ x s, v x s ≠ 0 → |s| ≤ L) → (∀ x s, |v x s| ≤ B) →
      MemLp (V.towerInput v) 2 V.towerMeasure ∧ lpNorm (V.towerInput v) 2 V.towerMeasure ≤ C*B := by
  obtain ⟨C,hC,hu⟩ := V.towerInput_bound L
  exact ⟨C,hC,fun v B hB hm hs hb => normalized_second_norm V.tower_mass
    (V.measurable_towerInput hm) (mul_nonneg hC.le hB) (ae_of_all _ (hu v B hs hb))⟩

/-- Pointwise convergence of tower inputs.
The support condition passes to the limit, and the same
finite sum represents every member and its limit. -/
theorem towerInput_tendsto {v : ℕ → X → ℝ → ℝ} {u : X → ℝ → ℝ}
    (hs : ∀ n x s, v n x s ≠ 0 → |s| ≤ L)
    (ht : ∀ x s, Tendsto (fun n => v n x s) atTop (𝓝 (u x s))) (z) :
    Tendsto (fun n => V.towerInput (v n) z) atTop (𝓝 (V.towerInput u z)) := by
  have hu (x s) (h : u x s ≠ 0) : |s| ≤ L := by
    obtain ⟨n,hn⟩ := ((ht x s).eventually (isOpen_ne.mem_nhds h)).exists
    exact hs n x s hn
  obtain ⟨N,_,hn⟩ := V.finite_origins L
  obtain ⟨A,_,ha⟩ := hn z
  let p := fun i => V.D.atOrigin i z
  have he (w : X → ℝ → ℝ) (hw : ∀ x s, w x s ≠ 0 → |s| ≤ L) :
      V.towerInput w z =
        (∫ x, T.B.timeS x ∂T.ν) * ∑ i ∈ A, w (p i).1.1 (p i).2 := by
    rw [towerInput,periodize,tsum_eq_sum (s := A) (fun i hi => by
      by_contra h
      exact hi (ha i (hw _ _ h)))]
  simp only [he u hu,he _ (hs _)]
  exact (tendsto_finsetSum A (fun i _ => ht (p i).1.1 (p i).2)).const_mul _

/-- Finite approximations of the initial family.
The finite centers are members of the prescribed input family,
so any integral constraint on the inputs holds at the centers. -/
theorem towerInput_nets (v : I → X → ℝ → ℝ) (hB : 0 ≤ B) (hγ : 0 < γ)
    (hm : ∀ i, Measurable (uncurry (v i)))
    (hs : ∀ i x s, v i x s ≠ 0 → |s| ≤ L)
    (hb : ∀ i x s, |v i x s| ≤ B)
    (hx : ∀ i x y s, |v i x s - v i y s| ≤ B * dist x y ^ γ)
    (ht : ∀ i x s t, |s-t| ≤ 1 → |v i x s - v i x t| ≤ B * |s-t|) :
    HasL2Nets V.towerMeasure (fun i => V.towerInput (v i)) := by
  let _ := T.future.2.1
  let _ : Nonempty X :=
    (nonempty_of_measure_ne_zero (T.mass.trans_ne one_ne_zero)).to_subtype.map Subtype.val
  let _ : IsFiniteMeasure V.towerMeasure := ⟨V.tower_mass.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨C,_,hu⟩ := V.towerInput_bound L
  apply HasL2Nets.of_pointwise (b := fun _ => C*B)
    (fun i => V.measurable_towerInput (hm i)) (integrable_const _)
    (fun i => ae_of_all _ (hu _ B (hs i) (hb i)))
  intro a
  obtain ⟨φ,hφ,u,h⟩ := profile_subsequence (fun n => v (a n)) hB hγ
    (fun n => hb (a n)) (fun n => hx (a n)) (fun n => ht (a n))
  exact ⟨φ,hφ,V.towerInput u,ae_of_all _ (V.towerInput_tendsto
    (v := fun n => v (a (φ n))) (fun n => hs (a (φ n))) h)⟩

end YoungStructure.Realization
end Flows.Framework
end
