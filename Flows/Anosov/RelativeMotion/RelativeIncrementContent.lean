module

public import Flows.Anosov.RelativeMotion.RelativeCornerSum

/-! # Extending rectangular increments -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
variable {a b c d : ℝ} {R S : Set (ℝ × ℝ)}

/-- Content of increments.
Combine the finitely supported corner coefficients. -/
def increments (F : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    AddContent ℝ {s ∈ cells | s ⊆ S} where
  toFun := fun R => ∑' p, F p * corner R p
  empty' := by
    have h := (corner_sum F (le_refl (0:ℝ)) (le_refl (0:ℝ))).tsum_eq
    simpa using h
  sUnion' := by
    intro I hi h hu
    have hs : (I : Set (Set (ℝ × ℝ))) ⊆ cells := fun _ hR => (hi hR).1
    have hh (R) (hR : R ∈ I) : Summable (fun p => F p * corner R p) := by
      obtain ⟨_,⟨a,b,hab,rfl⟩,_,⟨c,d,hcd,rfl⟩,rfl⟩ := hs hR
      exact (corner_sum F hab hcd).summable
    rw [← Summable.tsum_finsetSum hh]
    apply tsum_congr
    intro p
    rw [corner_union hs h hu.1,Finset.mul_sum]

/-- Value on one cell.
Recover the mixed difference at the four corners. -/
theorem increments_apply (F : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ))
    (hab : a ≤ b) (hcd : c ≤ d) :
    increments F S (Ioc a b ×ˢ Ioc c d) =
      F (b,d) - F (a,d) - (F (b,c) - F (a,c)) := by
  exact (corner_sum F hab hcd).tsum_eq

/-- Extension to a signed measure.
Retain the original domination bound. -/
theorem extend_increments (F : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ))
    (m : Measure (ℝ × ℝ)) [IsFiniteMeasure m] {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b c d : ℝ, a < b → c < d → Ioc a b ×ˢ Ioc c d ⊆ S →
      |F (b,d) - F (a,d) - (F (b,c) - F (a,c))| ≤ L * m.real (Ioc a b ×ˢ Ioc c d)) :
    ∃ σ : SignedMeasure (ℝ × ℝ), (∀ a b c d : ℝ, a < b → c < d →
      Ioc a b ×ˢ Ioc c d ⊆ S →
      σ (Ioc a b ×ˢ Ioc c d) = F (b,d) - F (a,d) - (F (b,c) - F (a,c))) ∧
      ∀ s, ‖σ s‖ₑ ≤ ENNReal.ofReal L * m s := by
  let μ := ENNReal.ofReal L • m
  have hm : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [_root_.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top m univ)⟩
  have hc : IsSetSemiring cells := rectangles_semiring IsSetSemiring.Ioc IsSetSemiring.Ioc
  have hb : ∀ s ∈ {s ∈ cells | s ⊆ S}, ‖increments F S s‖ₑ ≤ μ s := by
    rintro _ ⟨⟨_,⟨a,b,hab,rfl⟩,_,⟨c,d,hcd,rfl⟩,rfl⟩,hi⟩
    rw [increments_apply F S hab hcd]
    rcases hab.eq_or_lt with rfl | hab
    · simp
    rcases hcd.eq_or_lt with rfl | hcd
    · simp
    have h := ENNReal.ofReal_le_ofReal (hf a b c d hab hcd hi)
    rw [ENNReal.ofReal_mul hL,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    rw [← ofReal_norm,Real.norm_eq_abs]
    exact h
  have hj : ∀ s ∈ {s ∈ cells | s ⊆ S}, MeasurableSet s := by
    rintro _ ⟨⟨_,⟨a,b,_,rfl⟩,_,⟨c,d,_,rfl⟩,rfl⟩,_⟩
    exact measurableSet_Ioc.prod measurableSet_Ioc
  obtain ⟨s,hs,hs'⟩ := VectorMeasure.exists_extension_of_isSetSemiring_of_le_measure
    (inside_semiring hc S) hb hj
  refine ⟨s,?_,hs'⟩
  intro a b c d hab hcd hi
  exact (hs _ ⟨⟨_,⟨_,_,hab.le,rfl⟩,_,⟨_,_,hcd.le,rfl⟩,rfl⟩,hi⟩).trans
    (increments_apply _ _ hab.le hcd.le)

end Flows.Anosov.Relative
