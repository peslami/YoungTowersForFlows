module

public import Flows.Anosov.Records.RecordsImageBound

/-! # Estimates for the images of stopping displacements -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
variable {X J : Type} [MeasurableSpace X] [Countable J] [MeasurableSpace J]
    [MeasurableSingletonClass J] {ν : Measure X} [IsFiniteMeasure ν]
    {ι : J → Type} [∀ j, Countable (ι j)] {Z E : Set X}
    {Q : J → Set X} {w : X → ℝ} {t : J → ℕ} {s : J → ℝ} {label : X → J}
    {A c C L d m θ : ℝ}

/-- Two image bounds.
Apply the overlap estimate after removing the exceptional set of starting labels. -/
theorem both_images (D : ∀ j, Stopping ν (ι j)) (h : Measurable label) (hs : ∀ j, d ≤ s j)
    (he : MeasurableSet E) (hsub : ∀ j i, (D j).piece i ⊆ Q j)
    (hw : Integrable w ν) (hw2 : Integrable (fun x => w x ^ 2) ν)
    (hw' : ∀ᵐ x ∂ν, 0 < w x) (hA : 0 < A) (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hd : 0 < d) (hm : 1 ≤ m) (ht : 0 < θ)
    (hi : ∀ᵐ x ∂ν, Set.InjOn t {i | x ∈ Q i})
    (hu : ∀ᵐ x ∂ν, ∀ i, x ∈ Q i → ∀ j, x ∈ Q j → t i ≤ t j →
      s j ≤ A*exp (-(c*↑(t j-t i)))*s i)
    (hq : ∀ j, MeasurableSet (Q j)) (hz : ∀ᵐ x ∂ν, x ∈ Z → x ∈ Q (label x))
    (hp : ∀ j, ν.real (Q j) ≤ 2 * ν.real (D j).Y)
    (hj : ∀ j, ν.real ((label ⁻¹' {j}) ∩ Z) ≤ C * ((d/s j)^θ)^2 * ν.real (Q j))
    (hl : ∀ᵐ x ∂ν, ∀ j, x ∈ Q j → (∫ v in Q j, w v ^ 2 ∂ν) ≤ L * w x ^ 2 * ν.real (Q j)) :
    let μ := joint D (fun j => s j / d) label (initialWeight ν w Z)
    let K := (L+C)*scaleBound A c θ
    ImageBound (firstImage μ) E m θ (1+2*K) (∫ v in E, w v ∂ν) ∧
    ImageBound (secondImage μ) E m θ (1+2*K) (∫ v in E, w v ∂ν) := by
  have hb : 0 ≤ scaleBound A c θ :=
    mul_nonneg (Real.rpow_nonneg hA.le _) (tsum_nonneg fun _ => (exp_pos _).le)
  let W := {x | x ∈ Z ∧ x ∈ Q (label x)}
  have heq : Z =ᵐ[ν] W := by
    filter_upwards [hz] with x hx
    exact ⟨fun h => ⟨h,hx h⟩,fun h => h.1⟩
  have hm' : initialWeight ν w Z = initialWeight ν w W := by
    rw [initialWeight,initialWeight,Measure.restrict_congr_set heq]
  have hz' (j : J) : (label ⁻¹' {j}) ∩ W ⊆ Q j := by
    rintro x ⟨hx,_,hq'⟩
    rwa [show label x = j from hx] at hq'
  have hj' (j : J) :
      ν.real ((label ⁻¹' {j}) ∩ W) ≤ C * ((d/s j)^θ)^2 * ν.real (Q j) :=
    (measureReal_mono (inter_subset_inter Subset.rfl
      (show W ⊆ Z from fun _ hx => hx.1))).trans (hj j)
  rw [hm']
  apply images D (fun j => s j / d) h hw (hw'.mono fun _ hx => hx.le) he
    (fun j => (one_le_div hd).mpr (hs j)) hm
    (mul_nonneg (add_nonneg hL hC) hb)
  intro u hu'
  exact mixture_bound D he hsub hw hw2 hw' hA hc hC hL hd (zero_lt_one.trans_le hu')
    ht hi hu hq hz' hp hj' hl

end Flows.Anosov.Records
