module

public import ErgodicTheory.Spectral.EigenInterval

/-! # Eigenfunctions across consecutive roof intervals -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {b L R : ℝ} {f g : ℝ → ℂ} {z w : ℂ}

/-- One crossing.
Fix a starting height in the first interval. Translation by
the remaining time to the roof gives a full set of admissible
arrival heights in the second interval. Cancel the arrival phase. -/
theorem eigen_crossing_intervals (hL : 0 < L) (hR : 0 < R)
    (hf : ∀ᵐ s ∂volume.restrict (Ico 0 L), f s = Complex.exp (↑(b*s)*Complex.I) * z)
    (hg : ∀ᵐ s ∂volume.restrict (Ico 0 R), g s = Complex.exp (↑(b*s)*Complex.I) * w)
    (h : ∀ᵐ s ∂volume.restrict (Ico 0 L), ∀ᵐ t ∂volume, s+t-L ∈ Ico 0 R →
      g (s+t-L) = Complex.exp (↑(b*t)*Complex.I) * f s) :
    w = Complex.exp (↑(b*L)*Complex.I) * z := by
  have : (ae (volume.restrict (Ico 0 L))).NeBot :=
    ae_restrict_neBot.mpr (by rw [Real.volume_Ico,sub_zero]; exact (ENNReal.ofReal_pos.mpr hL).ne')
  obtain ⟨s,hs,ht⟩ := (hf.and h).exists
  have : (ae (volume.restrict (Ico 0 R))).NeBot :=
    ae_restrict_neBot.mpr (by rw [Real.volume_Ico,sub_zero]; exact (ENNReal.ofReal_pos.mpr hR).ne')
  have hu : ∀ᵐ u ∂volume.restrict (Ico 0 R),
      g u = Complex.exp (↑(b*(u+(L-s)))*Complex.I) * f s := by
    apply (ae_restrict_iff' measurableSet_Ico).mpr
    filter_upwards [(measurePreserving_add_right volume (L-s)).quasiMeasurePreserving.ae ht]
      with u he
    change s+(u+(L-s))-L ∈ Ico 0 R →
      g (s+(u+(L-s))-L) = Complex.exp (↑(b*(u+(L-s)))*Complex.I) * f s at he
    rw [show s+(u+(L-s))-L = u by ring] at he
    exact he
  obtain ⟨u,hu,hg'⟩ := (hu.and hg).exists
  apply mul_left_cancel₀ (Complex.exp_ne_zero (↑(b*u)*Complex.I))
  rw [← hg',hu,hs,← mul_assoc,← mul_assoc,← Complex.exp_add,← Complex.exp_add,
    ← add_mul,← add_mul,← Complex.ofReal_add,← Complex.ofReal_add,← mul_add,← mul_add]
  rw [show u+(L-s)+s = u+L by ring]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    {r : X → ℝ} {F : X × ℝ → ℂ} {Z : X → ℂ}

/-- Equation on the base.
Invariance gives positivity and the vertical representation on
both intervals for almost every starting point. -/
theorem eigen_crossing (hT : MeasurePreserving T μ μ) (hL : ∀ᵐ x ∂μ, 0 < r x)
    (hv : ∀ᵐ x ∂μ, ∀ᵐ s ∂volume.restrict (Ico 0 (r x)),
      F (x,s) = Complex.exp (↑(b*s)*Complex.I) * Z x)
    (h : ∀ᵐ x ∂μ, ∀ᵐ s ∂volume.restrict (Ico 0 (r x)), ∀ᵐ t ∂volume,
      s+t-r x ∈ Ico 0 (r (T x)) →
        F (T x,s+t-r x) = Complex.exp (↑(b*t)*Complex.I) * F (x,s)) :
    ∀ᵐ x ∂μ, Z (T x) = Complex.exp (↑(b*r x)*Complex.I) * Z x := by
  filter_upwards [hL,hv,h,hT.quasiMeasurePreserving.ae hL,hT.quasiMeasurePreserving.ae hv]
    with x hx hf he hx' hg
  exact eigen_crossing_intervals (f := fun s => F (x,s)) (g := fun s => F (T x,s))
    hx hx' hf hg he

/-- Measurable coefficient satisfying the base equation.
Use the same normalized vertical average for the representation
and the equation under one return. -/
theorem eigen_base (hT : MeasurePreserving T μ μ) (hr : Measurable r)
    (hL : ∀ᵐ x ∂μ, 0 < r x) (hF : Measurable F)
    (hv : ∀ᵐ x ∂μ, ∀ᵐ s ∂volume.restrict (Ico 0 (r x)), ∀ᵐ t ∂volume,
      s+t ∈ Ico 0 (r x) → F (x,s+t) = Complex.exp (↑(b*t)*Complex.I) * F (x,s))
    (h : ∀ᵐ x ∂μ, ∀ᵐ s ∂volume.restrict (Ico 0 (r x)), ∀ᵐ t ∂volume,
      s+t-r x ∈ Ico 0 (r (T x)) →
        F (T x,s+t-r x) = Complex.exp (↑(b*t)*Complex.I) * F (x,s)) :
    ∃ Z : X → ℂ, Measurable Z ∧
      (∀ᵐ x ∂μ, ∀ᵐ s ∂volume.restrict (Ico 0 (r x)),
        F (x,s) = Complex.exp (↑(b*s)*Complex.I) * Z x) ∧
      ∀ᵐ x ∂μ, Z (T x) = Complex.exp (↑(b*r x)*Complex.I) * Z x := by
  obtain ⟨Z,hZ,he⟩ := eigen_interval_family hr hL hF hv
  exact ⟨Z,hZ,he,eigen_crossing hT hL he h⟩

end
end Flows.Framework
