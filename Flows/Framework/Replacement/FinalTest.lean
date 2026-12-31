module

public import Flows.Framework.Replacement.TowerInput
public import Flows.Framework.Replacement.UnstableCutoff
public import ErgodicTheory.Spectral.DelayNets

/-! # A test on the suspension from a stable profile

The cutoff weights at the unstable origins have sum one.
Cauchy–Schwarz at a fixed tower point bounds the squared
test by a sum to which unfolding applies directly. -/

@[expose] public section
open MeasureTheory Set Filter Function Topology
open scoped ENNReal
noncomputable section
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
local notation "Z" => (X × (ℕ → ι)) × ℝ
variable {χ : ℝ → ℝ} {k l : X → ℝ → ℝ}

/-- Summation with a partition of unity.
The weights are nonnegative and sum to one, so their
squares sum to at most one on every finite subset. -/
theorem weighted_series_square {w a : ℤ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : HasSum w 1) (ha : Summable fun i => a i ^ 2) :
    (Summable fun i => w i * a i) ∧ (∑' i, w i * a i)^2 ≤ ∑' i, a i ^ 2 := by
  have h₁ (i) : w i ≤ 1 := by
    have h := hs.summable.sum_le_tsum {i} (fun j _ => hw j)
    simpa only [Finset.sum_singleton,hs.tsum_eq] using h
  have h₂ (i) : w i ^ 2 ≤ w i := by
    rw [sq]
    exact mul_le_of_le_one_right (hw i) (h₁ i)
  have ht : Summable fun i => w i * a i := by
    refine Summable.of_norm_bounded (hs.summable.add ha) (fun i => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw i)]
    change w i * |a i| ≤ w i + a i ^ 2
    nlinarith [sq_nonneg (w i - |a i|),sq_abs (a i),h₂ i,hw i,sq_nonneg (a i)]
  refine ⟨ht,?_⟩
  have he : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, w i * a i)
      atTop (𝓝 (∑' i, w i * a i)) := ht.hasSum
  apply le_of_tendsto (he.pow 2)
  refine Eventually.of_forall fun s => ?_
  have h₃ : ∑ i ∈ s, w i ^ 2 ≤ 1 := (Finset.sum_le_sum (fun i _ => h₂ i)).trans
    ((hs.summable.sum_le_tsum s (fun i _ => hw i)).trans_eq hs.tsum_eq)
  exact (Finset.sum_mul_sq_le_sq_mul_sq s w a).trans
    ((mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => sq_nonneg _) h₃).trans
      (ha.sum_le_tsum s (fun _ _ => sq_nonneg _)))

/-- Final test.
At each origin evaluate the profile at the stable height
and the cutoff at the unstable height. -/
def finalTest (χ : ℝ → ℝ) (k : X → ℝ → ℝ) :=
  V.periodize (fun z => V.cutoff χ z.1.2 (V.unstableHeight z) * k z.1.1 z.2)

/-- Measurability of the final test.
The two heights differ by the measurable shift of origins. -/
theorem measurable_finalTest (hcut : Measurable (uncurry (V.cutoff χ)))
    (hk : Measurable (uncurry k)) : Measurable (V.finalTest χ k) := by
  have ha : Measurable V.unstableHeight := measurable_snd.add
    (T.shift.comp (measurable_fst.fst.prodMk (V.measurable.comp measurable_fst.snd)))
  exact V.measurable_periodize ((hcut.comp (measurable_fst.snd.prodMk ha)).mul
    (hk.comp (measurable_fst.fst.prodMk measurable_snd)))

/-- Squares at the stable origins.
The future marginal identifies the unfolded integral
with the integral of the square of the profile. -/
theorem finalTest_majorant (hk : Measurable (uncurry k))
    (hi : MemLp (uncurry k) 2 (T.ν.prod volume)) :
    let q := fun z : Z => k z.1.1 z.2 ^ 2
    Integrable (V.periodize q) V.towerMeasure ∧
      (∀ᵐ z ∂V.towerMeasure, Summable fun i : ℤ => q (V.D.atOrigin i z)) ∧
      (∫ z, V.periodize q z ∂V.towerMeasure) =
        (∫ x, T.B.timeS x ∂T.ν)⁻¹ * ∫ p, (uncurry k p)^2 ∂T.ν.prod volume := by
  intro q
  let _ : IsFiniteMeasure V.E.m :=
    ⟨by rw [← Measure.snd_univ,V.E.mass]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  have hp : MeasurePreserving Prod.fst V.E.m T.ν := ⟨measurable_fst,V.E.marginal⟩
  have hf := hp.prod (MeasurePreserving.id (volume : Measure ℝ))
  have hq : Measurable q := (hk.comp hf.measurable).pow_const 2
  have hu := (memLp_two_iff_integrable_sq hk.aestronglyMeasurable).mp hi
  have hj : Integrable q (V.E.m.prod volume) := hf.integrable_comp_of_integrable hu
  refine ⟨V.integrable_periodize hq hj,V.origins_summable hq hj,?_⟩
  rw [V.periodize_nonneg hq hj (fun _ => sq_nonneg _)]
  congr 1
  exact (integral_map hf.measurable.aemeasurable
    (hu.aestronglyMeasurable.mono_measure hf.map_eq.le)).symm.trans
      (by rw [hf.map_eq])

/-- Absolute summability and pointwise bound.
Use the full sets for the partition and for the profile square
at the same tower point. -/
theorem finalTest_square (hm : Measurable χ) (hp : ∀ v, 0 ≤ χ v) (hu : (∫ v, χ v) = 1)
    (hk : Measurable (uncurry k)) (hi : MemLp (uncurry k) 2 (T.ν.prod volume)) :
    ∀ᵐ z ∂V.towerMeasure,
      (Summable fun i : ℤ => let p := V.D.atOrigin i z
        V.cutoff χ p.1.2 (V.unstableHeight p) * k p.1.1 p.2) ∧
      V.finalTest χ k z ^ 2 ≤ V.periodize (fun p => k p.1.1 p.2 ^ 2) z := by
  filter_upwards [V.cutoff_partition hm hp hu,(V.finalTest_majorant hk hi).2.1] with z hz hs
  exact weighted_series_square (a := fun i => k (V.D.atOrigin i z).1.1 (V.D.atOrigin i z).2)
    (fun _ => integral_nonneg (indicator_nonneg (fun v _ => hp v))) hz hs

/-- Second norm of the final test.
The square root of the inverse mean roof comes from unfolding
the squared profile with respect to the normalized tower measure. -/
theorem finalTest_lp (hm : Measurable χ) (hp : ∀ v, 0 ≤ χ v) (hu : (∫ v, χ v) = 1)
    (hcut : Measurable (uncurry (V.cutoff χ))) (hk : Measurable (uncurry k))
    (hi : MemLp (uncurry k) 2 (T.ν.prod volume)) :
    MemLp (V.finalTest χ k) 2 V.towerMeasure ∧
      lpNorm (V.finalTest χ k) 2 V.towerMeasure ≤
        Real.sqrt ((∫ x, T.B.timeS x ∂T.ν)⁻¹) * lpNorm (uncurry k) 2 (T.ν.prod volume) := by
  have hj := V.measurable_finalTest hcut hk
  have he := (V.finalTest_square hm hp hu hk hi).mono fun _ h => h.2
  obtain ⟨hi',_,ht⟩ := V.finalTest_majorant hk hi
  have hs : Integrable (fun z => V.finalTest χ k z ^ 2) V.towerMeasure :=
    hi'.mono' (hj.pow_const 2).aestronglyMeasurable
      (he.mono fun _ h => (Real.norm_of_nonneg (sq_nonneg _)).le.trans h)
  refine ⟨(memLp_two_iff_integrable_sq hj.aestronglyMeasurable).mpr hs,?_⟩
  have h := Real.sqrt_le_sqrt ((integral_mono_ae hs hi' he).trans_eq ht)
  rw [Real.sqrt_mul (inv_nonneg.mpr V.input_mean_pos.le)] at h
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hj.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hk.aestronglyMeasurable]
  simpa [Real.norm_eq_abs,sq_abs,Real.sqrt_eq_rpow] using h

/-- Subtraction of final tests.
Absolute summability on the intersection of two full sets
justifies subtraction term by term. -/
theorem finalTest_sub (hm : Measurable χ) (hp : ∀ v, 0 ≤ χ v) (hu : (∫ v, χ v) = 1)
    (hk : Measurable (uncurry k)) (hi : MemLp (uncurry k) 2 (T.ν.prod volume))
    (hl : Measurable (uncurry l)) (hj : MemLp (uncurry l) 2 (T.ν.prod volume)) :
    V.finalTest χ k - V.finalTest χ l =ᵐ[V.towerMeasure] V.finalTest χ (k-l) := by
  filter_upwards [V.finalTest_square hm hp hu hk hi,V.finalTest_square hm hp hu hl hj]
    with z hx hy
  simp only [Pi.sub_apply,finalTest,periodize,mul_sub]
  exact (hx.1.tsum_sub hy.1).symm

/-- Finite approximations of the final tests.
Scale the precision by the square root of the inverse mean roof.
The same indices give the centers on the tower. -/
theorem finalTest_nets {I : Type*} (hm : Measurable χ) (hp : ∀ v, 0 ≤ χ v)
    (hu : (∫ v, χ v) = 1) (hcut : Measurable (uncurry (V.cutoff χ)))
    (u : I → X → ℝ → ℝ) (hk : ∀ i, Measurable (uncurry (u i)))
    (hi : ∀ i, MemLp (uncurry (u i)) 2 (T.ν.prod volume))
    (hn : TimeMeans.HasL2Nets (T.ν.prod volume) (fun i => uncurry (u i))) :
    TimeMeans.HasL2Nets V.towerMeasure (fun i => V.finalTest χ (u i)) := by
  let C := Real.sqrt ((∫ x, T.B.timeS x ∂T.ν)⁻¹)
  have hC : 0 < C := Real.sqrt_pos.mpr (inv_pos.mpr V.input_mean_pos)
  intro δ hδ
  obtain ⟨S,hS,ha⟩ := hn (δ/C) (div_pos hδ hC)
  refine ⟨S,hS,fun i => ?_⟩
  obtain ⟨j,hj,hij⟩ := ha i
  refine ⟨j,hj,?_⟩
  rw [← toReal_eLpNorm,eLpNorm_congr_ae
    (V.finalTest_sub hm hp hu (hk i) (hi i) (hk j) (hi j)),toReal_eLpNorm]
  have hd : Measurable (uncurry (u i - u j)) := (hk i).sub (hk j)
  exact (V.finalTest_lp hm hp hu hcut hd ((hi i).sub (hi j))).2.trans
    ((mul_le_mul_of_nonneg_left hij hC.le).trans_eq (mul_div_cancel₀ δ hC.ne'))

end Flows.Framework.YoungStructure.Realization
end
