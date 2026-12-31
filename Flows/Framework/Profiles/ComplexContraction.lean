module

public import Flows.Framework.Profiles.AveragedContraction

/-! # Averaged stable contraction for complex tests -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
variable {g : M → ℂ}

/-- Squared complex norm. Integrate the two
squared components at fixed origins. -/
theorem difference_parts [BorelSpace M] (hr : UnitLip fun x => (g x).re)
    (hi : UnitLip fun x => (g x).im) (p q : M) (t : ℝ) :
    (∫ s in Ico (0:ℝ) 1, ‖g (ψ.act (s+t) p) - g (ψ.act (s+t) q)‖ ^ 2) =
      orbitDifference ψ (fun x => (g x).re) p q t t +
      orbitDifference ψ (fun x => (g x).im) p q t t := by
  unfold orbitDifference
  rw [← integral_add (hr.control.orbit_integrable zero_lt_one ψ p q t t)
    (hi.control.orbit_integrable zero_lt_one ψ p q t t)]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,sq_abs]
  simp only [sq]

/-- For Lemma 5.4. Complex averaged contraction. Each component
inherits the same supremum and Lipschitz bounds. -/
theorem complex_contraction (ht : T.ExponentialTail) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ (g : M → ℂ) (a b : ℝ), 0 ≤ a → 0 ≤ b → a+b ≤ 1 →
      (∀ p, ‖g p‖ ≤ a) → (∀ p q, ‖g p - g q‖ ≤ b * dist p q) →
      ∀ y v : Y, ∀ t : ℝ, 0 ≤ t →
      (∫ x, ∫ s in Ico (0:ℝ) 1,
        ‖g (ψ.act (s+t) (T.b (x,y))) - g (ψ.act (s+t) (T.b (x,v)))‖ ^ 2 ∂volume ∂T.ν)
        ≤ D * Real.exp (-c*t) := by
  let _ := T.phase_borel
  obtain ⟨c,D,hc,hD,h⟩ := averaged_contraction ht
  refine ⟨c,2*D,hc,by positivity,fun g a b ha hb hab hu hl y v t ht => ?_⟩
  have hr : UnitLip (fun x => (g x).re) := by
    refine ⟨a,b,ha,hb,hab,fun p => (Complex.abs_re_le_norm _).trans (hu p),fun p q => ?_⟩
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hl p q)
  have hi : UnitLip (fun x => (g x).im) := by
    refine ⟨a,b,ha,hb,hab,fun p => (Complex.abs_im_le_norm _).trans (hu p),fun p q => ?_⟩
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hl p q)
  obtain ⟨ir,br⟩ := h _ hr y v t ht
  obtain ⟨ii,bi⟩ := h _ hi y v t ht
  simp only [difference_parts hr hi,integral_add ir ii]
  linarith

end YoungStructure
end Flows.Framework
