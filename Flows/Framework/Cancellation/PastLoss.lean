module

public import Flows.Framework.Cancellation.CommonPast

/-! # Decay of the remainders at common replacements -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
open Boxes
variable {D : Boxes.Data X Y} {Z : Set X} {W : Set (X → ℝ≥0∞)}
    {C α β b r : ℝ} {x z : X} {y v : ℕ → ι}
variable {S : Set (ℕ → ι)} {δ : ℝ}

/-- Remainder relative to its own endpoint.
Compare the two normalized densities in the direction needed
to bound the loss from replacing the first by their minimum. -/
theorem pastLoss_le (hs : MeasurableSet S) (hδ : 0 ≤ δ)
    (hx : ∀ v, V.E.H x v ≤ (1+δ) * V.E.H z v)
    (hz : ∀ v, V.E.H z v ≤ (1+δ) * V.E.H x v) :
    V.pastLoss S x z ≤ ENNReal.ofReal (2*δ) • pastMeasure (V.E.K x) S := by
  have hm : Measurable (V.sectionDensity S x) :=
    (V.measurable_sectionDensity hs).comp (measurable_const.prodMk measurable_id)
  rw [← V.sectionDensity_measure hs x,← withDensity_smul _ hm.ennreal_ofReal]
  apply withDensity_mono
  refine Eventually.of_forall fun v => ?_
  have he := minimum_loss (V.sectionDensity_nonneg S x v)
    (V.sectionDensity_nonneg S z v) hδ (V.sectionDensity_compare hδ hx hz v)
  simpa only [Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_mul (by positivity : 0 ≤ 2*δ)]
    using ENNReal.ofReal_le_ofReal he

/-- Uniform geometric decay.
Both endpoints use the same constant and rate. Neither
depends on the section, its mass or the initial block length. -/
theorem pastLoss_decay :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ k : ℕ, ∀ x z : X, dist x z ≤ T.lam ^ k →
      ∀ S : Set (ℕ → ι), MeasurableSet S →
      let a := ENNReal.ofReal (L * (T.lam ^ T.ζ)^k)
      V.pastLoss S x z ≤ a • pastMeasure (V.E.K x) S ∧
      V.pastLoss S z x ≤ a • pastMeasure (V.E.K z) S := by
  obtain ⟨K,hK,h⟩ := V.relative_density
  refine ⟨2*K,by positivity,?_⟩
  intro k x z hd S hs a
  have hl := T.distortion.factor
  let δ := K * (T.lam ^ T.ζ)^k
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hw (p q : X) (hp : dist p q ≤ T.lam ^ k) (v : ℕ → ι) :
      V.E.H p v ≤ (1+δ) * V.E.H q v := by
    obtain ⟨J,hJ,hb⟩ := V.E.bounds
    have he := Real.rpow_le_rpow dist_nonneg hp T.distortion.exponent.le
    rw [pow_rpow_swap hl.le] at he
    exact (h p q v).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hK))
      ((inv_pos.mpr hJ).le.trans (hb q v).1))
  have hx := hw x z hd
  have hz := hw z x (by rwa [dist_comm])
  have he : a = ENNReal.ofReal (2*δ) := by unfold a δ; rw [mul_assoc]
  rw [he]
  exact ⟨V.pastLoss_le hs hδ hx hz,V.pastLoss_le hs hδ hz hx⟩

end
end Flows.Framework.YoungStructure.Realization
