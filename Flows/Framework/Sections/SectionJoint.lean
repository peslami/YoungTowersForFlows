module

public import Flows.Framework.Sections.SectionRegular

/-! # Normalizations of the section product -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical
noncomputable section
namespace Flows.Framework
variable {S X Y : Type*} [MeasurableSpace S]

namespace SectionAgreement
variable {A : SectionAgreement S}

namespace Product
variable {D : A.Product X Y} {f : S → S} {n : ℕ}
    {x z u w : X} {y v y' v' : Y}
variable [MeasurableSpace X] [MeasurableSpace Y] {i : ℕ × ℕ}
    {μ : Measure S} {ν : Measure X} {m : Measure Y}
open Filter Topology
open scoped ENNReal
variable {M : Type*} [MeasurableSpace M] [MetricSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S} {g : S → S} {lam C K L ζ : ℝ}

/-- Normalized density in (Q1). Bounds and both
section integrals are required only almost everywhere. -/
structure Joint (D : A.Product X Y) (μ : Measure S) (ν : Measure X) (m : Measure Y)
    (J : X → Y → ℝ) (L : ℝ) : Prop where
  chart : MeasurableEmbedding D.point
  positive : μ (range D.point) ≠ 0
  future : ν univ = 1
  past : m univ = 1
  lower : 1 ≤ L
  measurable : Measurable (uncurry J)
  density : μ.comap D.point = μ (range D.point) •
    (ν.prod m).withDensity (fun p => ENNReal.ofReal (J p.1 p.2))
  bound : ∀ᵐ p ∂ν.prod m, J p.1 p.2 ∈ Icc L⁻¹ L
  stable : ∀ᵐ x ∂ν, (∫ y, J x y ∂m) = 1
  unstable : ∀ᵐ y ∂m, (∫ x, J x y ∂ν) = 1

variable {J : X → Y → ℝ} (j : D.Joint μ ν m J L)

/-- Null sets of the joint law. The positive lower
bound holds on a set of full product measure. -/
theorem Joint.equiv (j : D.Joint μ ν m J L) : D.Equivalent μ ν m :=
  equivalent j.chart j.future j.past j.positive j.measurable
    (j.bound.mono fun _ h => (inv_pos.mpr (zero_lt_one.trans_le j.lower)).trans_le h.1) j.density

/-- Coordinate projections. Both normalizations are
preserved when the density is written with nonnegative real values. -/
theorem Joint.marginals (j : D.Joint μ ν m J L) :
    let ρ := (ν.prod m).withDensity (fun p => ENNReal.ofReal (J p.1 p.2))
    MeasurePreserving Prod.fst ρ ν ∧ MeasurePreserving Prod.snd ρ m := by
  let _ : IsFiniteMeasure ν := ⟨j.future.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure m := ⟨j.past.trans_lt ENNReal.one_lt_top⟩
  have hp : ∀ᵐ p ∂ν.prod m, 0 ≤ J p.1 p.2 :=
    j.bound.mono fun _ h => (inv_nonneg.mpr (zero_le_one.trans j.lower)).trans h.1
  refine ⟨⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩⟩
  · ext Z hz
    rw [Measure.map_apply measurable_fst hz,withDensity_apply _ (measurable_fst hz),
      show Prod.fst ⁻¹' Z = Z ×ˢ (univ : Set Y) by ext; simp,
      ← Measure.restrict_prod_eq_prod_univ,lintegral_prod _ (show Measurable (fun p : X × Y => J p.1 p.2) from j.measurable).ennreal_ofReal.aemeasurable]
    refine Eq.trans (lintegral_congr_ae (g := fun _ => 1) ?_) (by simp)
    filter_upwards [ae_restrict_of_ae j.stable,ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hp)]
      with x hx hx'
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hx) hx',
      hx,ENNReal.ofReal_one]
  · ext Z hz
    rw [Measure.map_apply measurable_snd hz,withDensity_apply _ (measurable_snd hz),
      show Prod.snd ⁻¹' Z = (univ : Set X) ×ˢ Z by ext; simp,← Measure.prod_restrict,
      Measure.restrict_univ,lintegral_prod_symm _ (show Measurable (fun p : X × Y => J p.1 p.2) from j.measurable).ennreal_ofReal.aemeasurable]
    refine Eq.trans (lintegral_congr_ae (g := fun _ => 1) ?_) (by simp)
    have hh := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
      (μ := m) (ν := ν)).quasiMeasurePreserving.ae hp)
    filter_upwards [ae_restrict_of_ae j.unstable,ae_restrict_of_ae hh] with y hy hy'
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hy) hy',
      hy,ENNReal.ofReal_one]

end Product
end SectionAgreement
end Flows.Framework
