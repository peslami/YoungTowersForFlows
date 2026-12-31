module

public import ErgodicTheory.NaturalExtension.DensityLimit

/-! # Normalizing the density over futures

Fix a reference future. Average the relative densities over the future
marginal, then divide by this average at each past. The denominator is
uniformly positive for all pasts, so the quotient retains the exponent
of the original distortion bound.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Flows.Framework.Past
variable {ι X Y : Type*} [MeasurableSpace X] {B : BranchData X Y ι}
    {q : ι → X → ℝ} {lam ζ C : ℝ} {ν : Measure X}

/-- Normalizing integral. This is computed for a
fixed reference future and a fixed symbolic past. -/
noncomputable def average (B : BranchData X Y ι) (q : ι → X → ℝ)
    (ν : Measure X) (z : X) (u : ℕ → ι) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (ratio B q z x u) ∂ν

/-- Joint density. The real-valued quotient permits
a direct comparison in the future metric. -/
noncomputable def density (B : BranchData X Y ι) (q : ι → X → ℝ)
    (ν : Measure X) (z x : X) (u : ℕ → ι) : ℝ :=
  ratio B q z x u / (average B q ν z u).toReal

variable [MetricSpace X]

/-- Bounds for the average. The same constants that
bound every relative density also bound its integral. -/
theorem Distortion.average_bounds (d : Distortion B q lam ζ C) (hν : ν univ = 1)
    (z : X) (u : ℕ → ι) :
    ENNReal.ofReal (Real.exp (-distortionBound lam ζ C)) ≤ average B q ν z u ∧
    average B q ν z u ≤ ENNReal.ofReal (Real.exp (distortionBound lam ζ C)) := by
  constructor
  · have he := lintegral_mono (μ := ν) (f := fun _ => ENNReal.ofReal
      (Real.exp (-distortionBound lam ζ C))) (g := fun x => ENNReal.ofReal (ratio B q z x u))
      fun x => ENNReal.ofReal_le_ofReal (d.ratio_bounds z x u).1
    simpa only [average, lintegral_const, hν, mul_one] using he
  · have he := lintegral_mono (μ := ν) (g := fun _ => ENNReal.ofReal
      (Real.exp (distortionBound lam ζ C))) (f := fun x => ENNReal.ofReal (ratio B q z x u))
      fun x => ENNReal.ofReal_le_ofReal (d.ratio_bounds z x u).2
    simpa only [average, lintegral_const, hν, mul_one] using he

/-- Finite positive normalization. In particular, the
conversion to a real denominator never converts infinity to zero. -/
theorem Distortion.average_finite (d : Distortion B q lam ζ C) (hν : ν univ = 1)
    (z : X) (u : ℕ → ι) :
    average B q ν z u ≠ ⊤ ∧ 0 < (average B q ν z u).toReal := by
  obtain ⟨hl,hu⟩ := d.average_bounds hν z u
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  exact ⟨ht, ENNReal.toReal_pos
    ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hl).ne' ht⟩

/-- Real denominator bounds. Both comparisons are
pointwise, including pasts of zero marginal mass. -/
theorem Distortion.denominator (d : Distortion B q lam ζ C) (hν : ν univ = 1)
    (z : X) (u : ℕ → ι) :
    Real.exp (-distortionBound lam ζ C) ≤ (average B q ν z u).toReal ∧
    (average B q ν z u).toReal ≤ Real.exp (distortionBound lam ζ C) := by
  obtain ⟨hl,hu⟩ := d.average_bounds hν z u
  constructor
  · simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono (d.average_finite hν z u).1 hl
  · simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hu

/-- Two-sided bounds. The upper bound and the reciprocal
lower bound are independent of both coordinates. -/
theorem Distortion.density_bounds (d : Distortion B q lam ζ C) (hν : ν univ = 1)
    (z x : X) (u : ℕ → ι) :
    let L := Real.exp (distortionBound lam ζ C) / Real.exp (-distortionBound lam ζ C)
    L⁻¹ ≤ density B q ν z x u ∧ density B q ν z x u ≤ L := by
  obtain ⟨hl,hu⟩ := d.denominator hν z u
  obtain ⟨hl',hu'⟩ := d.ratio_bounds z x u
  dsimp only [density]
  rw [inv_div]
  exact ⟨div_le_div₀ ((Real.exp_pos _).le.trans hl') hl' (d.average_finite hν z u).2 hu,
    div_le_div₀ (Real.exp_pos _).le hu' (Real.exp_pos _) hl⟩

/-- Uniform regularity in the future. The denominator
is the same at both futures. -/
theorem Distortion.density_holder (d : Distortion B q lam ζ C) (hν : ν univ = 1)
    (z x y : X) (u : ℕ → ι) :
    let D := distortionBound lam ζ C
    |density B q ν z x u - density B q ν z y u| ≤
      (Real.exp D * D / Real.exp (-D)) * dist x y ^ ζ := by
  dsimp only [density]
  have ha := (d.average_finite hν z u).2
  rw [← sub_div, abs_div, abs_of_pos ha, div_mul_eq_mul_div]
  exact div_le_div₀
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le d.geometric.1)
      (Real.rpow_nonneg dist_nonneg _)) (d.ratio_holder z x y u) (Real.exp_pos _) (d.denominator hν z u).1

/-- The quotient in extended nonnegative reals. This
form is used in both normalization identities. -/
theorem Distortion.density_eq (d : Distortion B q lam ζ C) (hν : ν univ = 1)
    (z x : X) (u : ℕ → ι) :
    ENNReal.ofReal (density B q ν z x u) =
    ENNReal.ofReal (ratio B q z x u) / average B q ν z u := by
  obtain ⟨ht,hp⟩ := d.average_finite hν z u
  rw [density, ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_toReal ht]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

/-- Measurability of the average. Integrate the joint
function with the past held fixed. -/
theorem Distortion.average_measurable (d : Distortion B q lam ζ C)
    (ν : Measure X) [IsFiniteMeasure ν]
    (hf : ∀ i, Measurable (B.inverse i)) (hq : ∀ i, Measurable (q i)) (z : X) :
    Measurable (average B q ν z) :=
  Measurable.lintegral_prod_left (f := fun x u => ENNReal.ofReal (ratio B q z x u))
    (d.ratio_measurable hf hq z).ennreal_ofReal

/-- Measurability of the density. Both numerator and
denominator are measurable for the product measurable space. -/
theorem Distortion.density_measurable (d : Distortion B q lam ζ C)
    (ν : Measure X) [IsFiniteMeasure ν]
    (hf : ∀ i, Measurable (B.inverse i)) (hq : ∀ i, Measurable (q i)) (z : X) :
    Measurable (Function.uncurry (density B q ν z)) :=
  (d.ratio_measurable hf hq z).div
    ((d.average_measurable ν hf hq z).ennreal_toReal.comp measurable_snd)

/-- Integral in the future. This holds at each fixed
symbolic past. -/
theorem Distortion.density_future (d : Distortion B q lam ζ C) (hν : ν univ = 1)
    (hf : ∀ i, Measurable (B.inverse i)) (hq : ∀ i, Measurable (q i))
    (z : X) (u : ℕ → ι) :
    (∫⁻ x, ENNReal.ofReal (density B q ν z x u) ∂ν) = 1 := by
  have hm : Measurable fun x => ENNReal.ofReal (ratio B q z x u) :=
    ((d.ratio_measurable hf hq z).comp
      (measurable_id.prodMk (measurable_const (a := u)))).ennreal_ofReal
  simp_rw [d.density_eq hν,div_eq_mul_inv]
  rw [lintegral_mul_const _ hm, ← div_eq_mul_inv]
  have h0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le (d.average_bounds hν z u).1
  exact ENNReal.div_self h0.ne' (d.average_finite hν z u).1

end Flows.Framework.Past
