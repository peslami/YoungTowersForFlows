module

public import ErgodicTheory.NaturalExtension.Ratio
public import ErgodicTheory.NaturalExtension.PastKernel

/-! # Identifying the limiting density

The finite ratios give the exact integral on every cylinder of length
at most the depth of the ratio. Dominated convergence identifies the
limiting density against a fixed reference measure.
-/

@[expose] public section
open MeasureTheory Filter Set Topology PiNat
open scoped ENNReal

namespace Flows.Framework.Past

variable {ι X Y : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {B : BranchData X Y ι} {q : ι → X → ℝ} {K : X → Measure (ℕ → ι)}

/-- Shorter cylinders. Agreement of two measures at
depth n implies agreement at each smaller depth. -/
theorem shorten {μ ν : Measure (ℕ → ι)} {n m : ℕ}
    (he : ∀ u, μ (cylinder u n) = ν (cylinder u n)) (hm : m ≤ n) :
    ∀ u, μ (cylinder u m) = ν (cylinder u m) := by
  induction hm using Nat.decreasingInduction with
  | self => exact he
  | of_succ k _ ih =>
    intro u
    have hd : Pairwise (Function.onFun Disjoint
        (fun i => cylinder (Function.update u k i) (k+1))) := by
      intro i j hij
      apply disjoint_left.mpr
      rintro v hv hw
      have h := (hv k (Nat.lt_succ_self k)).symm.trans (hw k (Nat.lt_succ_self k))
      exact hij (by simpa using h)
    have hs (i : ι) := measurable_cylinder (Function.update u k i) (k+1)
    rw [← iUnion_cylinder_update u k,measure_iUnion hd hs,measure_iUnion hd hs]
    exact tsum_congr fun i => ih _

omit [Countable ι] in
/-- Integral at the given depth. On each cylinder the
ratio is constant and its denominator is the mass of that cylinder. -/
theorem CylinderMass.ratioAt_cylinder (h : CylinderMass B q K)
    (hq : ∀ i x, 0 < q i x) (z x : X) (n : ℕ) (u : ℕ → ι) :
    ((K z).withDensity (fun v => ENNReal.ofReal (ratioAt B q z n x v))) (cylinder u n) =
      K x (cylinder u n) := by
  have hm := measurable_cylinder u n
  rw [withDensity_apply _ hm]
  have he : EqOn (fun v => ENNReal.ofReal (ratioAt B q z n x v))
      (fun _ => ENNReal.ofReal (ratioAt B q z n x u)) (cylinder u n) := by
    intro v hv
    simp only [ratioAt,word_eq hv]
  rw [setLIntegral_congr_fun hm he,setLIntegral_const,h _ _ _,h _ _ _,ratioAt,
    ← ENNReal.ofReal_mul' (weight_pos B q hq _ _).le,
    div_mul_cancel₀ _ (weight_pos B q hq _ _).ne']

/-- Integral at later depths. The integral on the original
cylinder stays constant once its symbols have been fixed. -/
theorem CylinderMass.ratioAt_later (h : CylinderMass B q K)
    (hq : ∀ i x, 0 < q i x) (z x : X) (m n : ℕ) (hmn : m ≤ n) (u : ℕ → ι) :
    (∫⁻ v in cylinder u m, ENNReal.ofReal (ratioAt B q z n x v) ∂K z) =
      K x (cylinder u m) := by
  rw [← withDensity_apply _ (measurable_cylinder u m)]
  exact shorten (h.ratioAt_cylinder hq z x n) hmn u

variable [Nonempty ι] [MetricSpace X] [MeasurableSpace X] {lam ζ C : ℝ}

/-- Relative density formula. For every ordered pair of
futures the first measure of pasts has the limiting density with respect
to the second. -/
theorem CylinderMass.relative (h : CylinderMass B q K) (d : Distortion B q lam ζ C)
    (hf : ∀ i, Measurable (B.inverse i)) (hq : ∀ i, Measurable (q i)) (z x : X) :
    K x = (K z).withDensity (fun u => ENNReal.ofReal (ratio B q z x u)) := by
  have hfin (a : X) : IsFiniteMeasure (K a) := ⟨by rw [h.mass]; exact ENNReal.one_lt_top⟩
  let _ := hfin x
  let _ := hfin z
  apply measure_ext
  intro u m
  rw [withDensity_apply _ (measurable_cylinder u m)]
  let μ := (K z).restrict (cylinder u m)
  let f (n : ℕ) (v : ℕ → ι) := ENNReal.ofReal (ratioAt B q z n x v)
  let g (v : ℕ → ι) := ENNReal.ofReal (ratio B q z x v)
  let A := ENNReal.ofReal (Real.exp (distortionBound lam ζ C))
  have hm (n : ℕ) : Measurable (f n) :=
    ((ratioAt_measurable hf hq z n).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hb (n : ℕ) : f n ≤ᵐ[μ] fun _ => A :=
    Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal (d.ratioAt_le z x v n)
  have hi : (∫⁻ _v, A ∂μ) ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have ht : ∀ᵐ v ∂μ, Tendsto (fun n => f n v) atTop (𝓝 (g v)) :=
    Eventually.of_forall fun v =>
      (ENNReal.continuous_ofReal.tendsto _).comp (d.ratioAt_limit z x v)
  have hl := tendsto_lintegral_of_dominated_convergence (fun _ => A) hm hb hi ht
  have hconst : Tendsto (fun n => ∫⁻ v, f n v ∂μ) atTop (𝓝 (K x (cylinder u m))) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun n hn =>
      (h.ratioAt_later d.positive z x m n hn u).symm)
  exact tendsto_nhds_unique hconst hl

end Flows.Framework.Past
