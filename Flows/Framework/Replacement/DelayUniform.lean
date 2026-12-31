module

public import Flows.Framework.Replacement.ArrivalDecay
public import Flows.Framework.Replacement.DelayPairing
public import Flows.Framework.Replacement.InputNets
public import Flows.Framework.Replacement.OutputNets
public import Flows.Framework.Eigenfunctions.TowerEigen

/-! # Uniform smallness of the delayed profiles

Include every real delay in the family of final tests. After
choosing a common time for all correlations, take the test
indexed by the initial profile and that very time. -/

@[expose] public section
open MeasureTheory Set Function
open scoped ENNReal
noncomputable section
namespace Flows.Framework.YoungStructure.Realization
open TimeMeans
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
variable {χ : ℝ → ℝ} {K L A B c γ ε : ℝ} {I J : Type*}

/-- Uniform bounds for final tests.
The exponential bound controls the second norm on the whole
height axis. The normalized tower contributes the inverse
square root of the mean roof. -/
theorem decay_tests (hχ : Smoothing χ K) (u : J → X → ℝ → ℝ)
    (hA : 0 ≤ A) (hc : 0 < c) (hg : 0 < γ) (hu : ∀ j, ProfileDecay (u j) γ A c) :
    (∀ j, MemLp (uncurry (u j)) 2 (T.ν.prod volume)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ (∀ j, MemLp (V.finalTest χ (u j)) 2 V.towerMeasure) ∧
      (∀ j, lpNorm (V.finalTest χ (u j)) 2 V.towerMeasure ≤ C) ∧
      HasL2Nets V.towerMeasure (fun j => V.finalTest χ (u j)) := by
  let _ := T.future.2.1
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨E,hE,hb⟩ := output_lp T.ν hc
  have hi (j) := hb (u j) A hA (hu j).measurable (hu j).size
  have ht (j) := V.finalTest_lp hχ.continuous.measurable hχ.nonneg hχ.mass
    (V.measurable_cutoff hχ) (hu j).measurable (hi j).1
  refine ⟨fun j => (hi j).1,Real.sqrt ((∫ x, T.B.timeS x ∂T.ν)⁻¹) * (E*A),
    by positivity,fun j => (ht j).1,
    fun j => (ht j).2.trans (mul_le_mul_of_nonneg_left (hi j).2 (Real.sqrt_nonneg _)),?_⟩
  apply V.finalTest_nets hχ.continuous.measurable hχ.nonneg hχ.mass
    (V.measurable_cutoff hχ) u (fun j => (hu j).measurable) (fun j => (hi j).1)
  have he (s : ℝ) : A * Real.exp (-c*|s|) ≤ A := mul_le_of_le_one_right hA
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      (abs_nonneg _)))
  exact output_nets T.ν u hA hc hg (fun j => (hu j).measurable) (fun j => (hu j).size)
    (fun j x z s => ((hu j).spatial x z s).trans
      (mul_le_mul_of_nonneg_right (he s) (by positivity)))
    (fun j x s t h => ((hu j).height x s t h).trans
      (mul_le_mul_of_nonneg_right (he s) (abs_nonneg _)))

/-- One delay for all inputs.
The initial profiles have integral zero on the tower. The
final tests range over the full family of delayed profiles,
with no restriction on the second time parameter. -/
theorem delay_uniform (ht : T.ExponentialTail)
    (he : V.D.flow.EigenConstants V.towerMeasure V.tower_preserves)
    (hχ : Smoothing χ K) (v : I → X → ℝ → ℝ)
    (hB : 0 ≤ B) (hg : 0 < γ) (hz : γ ≤ T.ζ)
    (hm : ∀ i, Measurable (uncurry (v i)))
    (hs : ∀ i x s, v i x s ≠ 0 → |s| ≤ L)
    (hv : ∀ i, PointwiseRegular (v i) γ B)
    (h₀ : ∀ i, (∫ z, V.towerInput (v i) z ∂V.towerMeasure) = 0)
    (D₀ : ℝ) (hε : 0 < ε) :
    ∃ D, D₀ ≤ D ∧ ∀ i, MemLp (uncurry (V.delayedProfile χ (v i) D)) 2 (T.ν.prod volume) ∧
      (∫ p, V.delayedProfile χ (v i) D p.1 p.2 ^ 2 ∂T.ν.prod volume) ≤ ε := by
  let _ : IsFiniteMeasure V.towerMeasure := ⟨V.tower_mass.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨R,hR⟩ := T.bounded
  obtain ⟨A,c,hA,hc,hd⟩ := V.delayedProfile_decay ht hχ L
  let u := fun j : I × ℝ => V.delayedProfile χ (v j.1) j.2
  have hu (j : I × ℝ) : ProfileDecay (u j) γ (A*B) c :=
    hd _ γ B (hm j.1) (hs j.1) (hv j.1) hB hg hz j.2
  obtain ⟨hi,E,hE,hg',hb',hn'⟩ := V.decay_tests hχ u (mul_nonneg hA hB) hc hg hu
  obtain ⟨C,hC,hf⟩ := V.towerInput_lp L
  have hf' (i) := hf _ B hB (hm i) (hs i) (hv i).2.1
  have hn := V.towerInput_nets v hB hg hm hs (fun i => (hv i).2.1)
    (fun i => (hv i).2.2.2) (fun i x s t _ => input_height (hv i) x s t)
  obtain ⟨D,hD,hsmall⟩ := common_delay_nets (fun f => V.tower_continuous f) he V.tower_mass
    (fun i => V.towerInput (v i)) (fun j => V.finalTest χ (u j))
    (fun i => (hf' i).1) hg' h₀ (mul_nonneg hC.le hB) hE
    (fun i => (hf' i).2) hb' hn hn' (max D₀ (L+R+2)) hε
  obtain ⟨hD₀,hD'⟩ := max_le_iff.mp hD
  refine ⟨D,hD₀,fun i => ⟨hi (i,D),?_⟩⟩
  have hb (x s) : |u (i,D) x s| ≤ A*B := ((hu (i,D)).size x s).trans
    (mul_le_of_le_one_right (mul_nonneg hA hB) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (abs_nonneg _))))
  have ha := V.integrable_arrival ht hχ (hm i) (hs i) (hv i) hB hg hz D
  have hpair := V.delay_pairing hχ hR (hs i) hD' (hm i) ha (hu (i,D)).measurable hb
  simp only [sq]
  exact hpair.le.trans ((le_abs_self _).trans (hsmall i (i,D)))

end Flows.Framework.YoungStructure.Realization
