module

public import Flows.Framework.Sections.SectionObservation

/-! # Changing the reference future for the unstable origins -/

@[expose] public section
open Set Function MeasureTheory Real
open scoped Classical ENNReal
noncomputable section
namespace Flows.Framework
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MeasurableSpace X] [MeasurableSpace Y] {ψ : BorelFlow M}
    {D : RectangleReturn ψ X Y ι} {H : Alignment D} {K c L ζ : ℝ}
variable [MetricSpace X] {u w : X × Y → M}

/-- Tests at unstable origins. These are exactly
the backward and orbit translation bounds of the section criterion. -/
structure BorelFlow.UnstableTests (ψ : BorelFlow M) (u : X × Y → M) (ζ L : ℝ) : Prop where
  unstable : ∀ g, UnitLip g → ∀ x z y t, 1 ≤ t →
    orbitDifference ψ g (u (x,y)) (u (z,y)) (-t) (-t) ≤ L * dist x z ^ ζ
  shift : ∀ g, UnitLip g → ∀ x y s a, |a| ≤ (1 : ℝ) →
    orbitDifference ψ g (ψ.act s (u (x,y))) (ψ.act s (u (x,y))) a 0 ≤ L * |a| ^ ζ

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Changing the reference future. The additional delay
depends only on the past and is nonnegative. Both original tests apply
with their original constants. -/
theorem BorelFlow.UnstableTests.delay (h : ψ.UnstableTests u ζ L)
    (he : ∀ y, ∃ a : ℝ, 0 ≤ a ∧ ∀ x, w (x,y) = ψ.act (-a) (u (x,y))) :
    ψ.UnstableTests w ζ L := by
  constructor
  · intro g hg x z y t ht
    obtain ⟨a,ha,hh⟩ := he y
    have h' := h.unstable g hg x z y (t+a) (by linarith)
    rw [hh,hh,orbitDifference]
    simp only [← ψ.add, add_assoc, ← neg_add]
    exact h'
  intro g hg x y s a ha
  obtain ⟨b,_,hh⟩ := he y
  rw [hh,← ψ.add]
  exact h.shift g hg _ _ _ _ ha

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Restriction to futures. An isometric inclusion
preserves both bounds. -/
theorem BorelFlow.UnstableTests.restrict {Z : Type*} [MetricSpace Z]
    (h : ψ.UnstableTests u ζ L) (e : Z → X) (he : Isometry e) :
    ψ.UnstableTests (u ∘ Prod.map e id) ζ L := by
  constructor
  · intro g hg x z y t ht
    rw [← he.dist_eq x z]
    exact h.unstable g hg _ _ _ _ ht
  exact fun g hg _ _ _ _ ha => h.shift g hg _ _ _ _ ha

/-- All elapsed-time estimates. Use the lower bound
on the grouped clock to pass from elapsed time to the number of completed
returns. -/
theorem Alignment.Late.estimates [BorelSpace M] (h : H.Late c K)
    (hc : 0 < c) (hk : 0 < K) (hu : ψ.UnstableTests H.unstable ζ L)
    (E : Tower.PartialReturn X) :
    TimeEstimates ψ H.stable H.unstable E (exp (-c*E.c)) ζ
      (max ((4+K)*exp (c*(K+H.K))) L) := by
  constructor
  · intro g hg x y v t ht
    refine (h.stable hc hk x y v g hg t).trans
      (mul_le_mul (le_max_left _ _) ?_ (exp_pos _).le (by positivity))
    rw [← exp_nat_mul,exp_le_exp]
    have he := (le_div_iff₀ E.positive).mp (E.bound x ht)
    exact (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hc.le)).trans_eq (by ring)
  · intro g hg x z y t ht
    exact (hu.unstable g hg x z y t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
  intro g hg x y s a ha
  exact (hu.shift g hg x y s a ha).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _))

end Flows.Framework
