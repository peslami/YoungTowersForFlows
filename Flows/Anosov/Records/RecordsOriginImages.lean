module

public import Flows.Anosov.Records.RecordsPairedJumps
public import Flows.Anosov.Records.RecordsOrigins
public import Flows.Anosov.Records.RecordsBothImages

/-! # Image estimates from predecessor labels -/

@[expose] public section
open Set Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open ArcPartitions
variable {I : ArcCell} {l d : ℝ} {f h : ℕ → ℝ → ℝ} {s : ℕ → ArcCell → ℝ}
    {K : ℕ} {Z Y : Set ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ArcPartitions I f l}
    {κ R H a L W : ℝ} {p : ℝ → F.origins h s d Z Y}

/-- Fiber estimate.
Control the labels assigned to each preceding record. -/
theorem Jumps.fiber (g : Jumps F h s Y ν κ R H a) (hd : 0 < d)
    (hy : MeasurableSet Y)
    (hv : ∀ n, ∀ Q ∈ (F.atBlock n).cells, 0 < ν Q.labels)
    (hp : ∀ᵐ x ∂ν, x ∈ Z → x ∈ F.earlier h s d Y (p x).val.1 (p x).val.2)
    (j : F.origins h s d Z Y) :
    ν.real ((p ⁻¹' {j}) ∩ Z) ≤
      R * ((d/s j.val.1 j.val.2)^(κ/2))^2 * ν.real j.val.2.labels := by
  have hq := j.property.1
  have hh := hd.trans hq.above
  let E := F.earlier h s d Y j.val.1 j.val.2
  have he : p ⁻¹' {j} ∩ Z ≤ᵐ[ν] E := by
    filter_upwards [hp] with x hx
    intro hv
    have h' := hx hv.2
    rwa [show p x = j from hv.1] at h'
  have hμ : 0 < ν.real j.val.2.labels :=
    ENNReal.toReal_pos (hv _ _ hq.1).ne' (measure_ne_top _ _)
  have hb : ν.real E / ν.real j.val.2.labels ≤ R * (d/s j.val.1 j.val.2)^κ := by
    obtain ⟨_,hl,hu⟩ := g.integral d hd _ _ hq
    have ht := hl.trans hu
    have he' : E ⊆ j.val.2.labels := fun _ hx => hx.1.2
    rw [Measure.real_def,smul_apply,smul_eq_mul,Measure.restrict_apply (F.earlier_measurable hy),
      inter_eq_self_of_subset_left he',ENNReal.toReal_mul,ENNReal.toReal_inv,inv_mul_eq_div] at ht
    exact ht
  rw [← Real.rpow_mul_natCast (div_nonneg hd.le hh.le),Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)).trans
    ((div_le_iff₀ hμ).mp hb)

/-- Parents of the initial interval.
View origin records inside the full interval. -/
def initial_parent (j : F.origins h s d Z Y) : F.parents h s d Y 0 I :=
  ⟨j.val,j.property.1,Nat.zero_le _,(F.atBlock j.val.1).sub _ j.property.1.1⟩

/-- Both images.
Apply the jump bound with half the jump exponent. -/
theorem Jumps.images [MeasurableSpace (F.origins h s d Z Y)]
    [MeasurableSingletonClass (F.origins h s d Z Y)] {w : ℝ → ℝ} {C m : ℝ}
    (g : Jumps F h s Y ν κ R H a) (hb : F.Bounds h s Y K L W H a)
    (hk : 0 < K) (hH : 0 < H) (ha : 0 < a) (hκ : 0 < κ) (hR : 0 < R)
    (hd : 0 < d) (hy : MeasurableSet Y)
    (hv : ∀ n, ∀ Q ∈ (F.atBlock n).cells, 0 < ν Q.labels)
    (hp : ∀ᵐ x ∂ν, x ∈ Z → x ∈ F.earlier h s d Y (p x).val.1 (p x).val.2)
    (hm : ∀ j, MeasurableSet (p ⁻¹' {j}))
    (D : ∀ j : F.origins h s d Z Y, Stopping ν (F.selected h s d Y j.val.2))
    (hsub : ∀ j i, (D j).piece i ⊆ j.val.2.labels)
    (hmass : ∀ j, ν.real j.val.2.labels ≤ 2 * ν.real (D j).Y)
    (hw : Integrable w ν) (hw2 : Integrable (fun x => w x ^ 2) ν)
    (hw' : ∀ᵐ x ∂ν, 0 < w x) (hC : 0 ≤ C)
    (hl : ∀ᵐ x ∂ν, ∀ n, ∀ Q ∈ (F.atBlock n).cells, x ∈ Q.labels →
      (∫ v in Q.labels, w v ^ 2 ∂ν) ≤ C * w x ^ 2 * ν.real Q.labels)
    {E : Set ℝ} (he : MeasurableSet E) (hm' : 1 ≤ m) :
    let μ := joint D (fun j => s j.val.1 j.val.2 / d) p (initialWeight ν w Z)
    let B := (C+R)*scaleBound H a (κ/2)
    ImageBound (firstImage μ) E m (κ/2) (1+2*B) (∫ v in E, w v ∂ν) ∧
    ImageBound (secondImage μ) E m (κ/2) (1+2*B) (∫ v in E, w v ∂ν) := by
  refine both_images (Q := fun j : F.origins h s d Z Y => j.val.2.labels)
    (s := fun j => s j.val.1 j.val.2) (t := fun j => K*j.val.1) D
    (measurable_to_countable' hm) (fun j => j.property.1.above.le) he hsub hw hw2 hw'
    hH ha hR.le hC hd hm' (half_pos hκ) ?_ ?_ (fun _ => measurableSet_Ico) ?_ hmass
    (g.fiber hd hy hv hp) ?_
  · filter_upwards with x
    intro i hi j hj ht
    have he : initial_parent i = initial_parent j := parents_injective (x := x) hk hi hj ht
    have he' := congrArg Subtype.val he
    exact Subtype.ext he'
  · filter_upwards with x
    exact fun i hi j hj ht => hb.parents_le hk (initial_parent i) hi (initial_parent j) hj ht
  · filter_upwards [hp] with x hx
    exact fun hz => (hx hz).1.2
  filter_upwards [hl] with x hx
  exact fun j => hx _ _ j.property.1.1

end Flows.Anosov.Records
