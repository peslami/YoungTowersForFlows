module

public import Flows.Anosov.Equilibrium.EquilibriumGeometricFactor
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! # Length estimates for a family of covers in arclength coordinates -/

@[expose] public section
open Set Metric MeasureTheory Filter Function
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.TimedCover
variable {I : Type} (B : TimedCover ℝ I)

/-- Lower bound from a single ball estimate.
Sum the lengths of an arbitrary countable cover with nonnegative durations. -/
theorem length_lower {c : ℝ≥0∞} (Z : Set ℝ)
    (h : ∀ i, 0 ≤ B.time i → c * volume (B.ball i) ≤ B.cost i) :
    c * volume Z ≤ B.value Z := by
  refine le_iSup_of_le 0 (le_iInf fun E => ?_)
  let _ := E.property.1.to_subtype
  have hh := E.property.2.2
  rw [biUnion_eq_iUnion] at hh
  refine (mul_le_mul_right ((measure_mono hh).trans (measure_iUnion_le _)) c).trans ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i => h i.val (E.property.2.1 i.val i.property)

/-- Upper bound from inscribed intervals.
Use the Besicovitch covering theorem on the initial leaf.
Only the chosen radii need to have a controlled covering cost. -/
theorem length_upper {K : ℝ≥0∞} (hK : K ≠ ⊤) (Z : Set ℝ)
    (h : ∀ T x : ℝ, ∀ δ > 0, ∃ r ∈ Ioo (0:ℝ) δ, ∃ i,
      T ≤ B.time i ∧ closedBall x r ⊆ B.ball i ∧
      B.cost i ≤ K * volume (closedBall x r)) :
    B.value Z ≤ K * volume Z := by
  have ht : Tendsto (fun a : ℝ≥0∞ => K * (volume Z + a)) (𝓝[>] 0) (𝓝 (K * (volume Z + 0))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    apply ENNReal.Tendsto.const_mul (tendsto_const_nhds.add tendsto_id)
    exact Or.inr hK
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [mem_Ioi] at ha
  refine iSup_le fun T => ?_
  let f (x : ℝ) := {r : ℝ | ∃ i, T ≤ B.time i ∧ closedBall x r ⊆ B.ball i ∧
    B.cost i ≤ K * volume (closedBall x r)}
  have hf (x : ℝ) (_ : x ∈ Z) (δ : ℝ) (hd : 0 < δ) : (f x ∩ Ioo 0 δ).Nonempty := by
    obtain ⟨r,hr,i,hi⟩ := h T x δ hd
    exact ⟨r,⟨i,hi⟩,hr⟩
  obtain ⟨t,r,hc,_,hr,hz,hv⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le volume ha.ne' f Z hf
  let _ := hc.to_subtype
  have hr' (x : t) := hr x x.property
  unfold f at hr'
  simp only [mem_ofPred_eq] at hr'
  choose j hj hj' hj'' using hr'
  have hg : B.Covers Z T (range j) := by
    refine ⟨countable_range j,forall_mem_range.mpr hj,?_⟩
    intro z h'
    obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp (hz h')
    let y : t := ⟨x,hx⟩
    exact mem_iUnion₂.mpr ⟨j y,mem_range_self y,hj' y hx'⟩
  refine iInf_le_of_le ⟨range j,hg⟩ (le_trans ?_ (mul_le_mul_right hv K))
  rw [← ENNReal.tsum_mul_left]
  have hs (k : range j) : ∃ x : t, j x = k.val := k.property
  choose u hu using hs
  have hi : Injective u := fun x y e => Subtype.ext ((hu x).symm.trans (e ▸ hu y))
  refine CompleteLattice.summable.tsum_le_tsum_of_inj u hi (fun _ _ => zero_le)
    (fun k => ?_) CompleteLattice.summable
  exact (congrArg B.cost (hu k).symm).trans_le (hj'' (u k))

end Flows.Anosov.TimedCover
