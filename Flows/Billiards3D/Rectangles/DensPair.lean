import Flows.Billiards3D.Rectangles.DensBranch

/-! # DensPair -/

open MeasureTheory Set Filter
noncomputable section
namespace Flows.Billiards3D.Section.Density.Prefix
variable {X Y K : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {H : X × Y → ℝ} {r : ℕ → ℝ}
    {P : Prefix X K} {n : ℕ} {x u : X}

/-- Use an intermediate point of the positive cell to
compare two selected futures, avoiding exceptional pairs. -/
theorem compare (hx : P.SectionBound μ ν H r x) (hu : P.SectionBound μ ν H r u)
    (he : P.key n x = P.key n u) (hm : P.live μ x n) :
    ∀ᵐ y ∂ν, |H (x,y)-H (u,y)| ≤ 2*r n := by
  have hz : ∃ z, P.key n z = P.key n x ∧
      (∀ᵐ y ∂ν, |H (x,y)-H (z,y)| ≤ r n) ∧
      (∀ᵐ y ∂ν, |H (u,y)-H (z,y)| ≤ r n) := by
    by_contra h
    apply hm
    have h' : ∀ᵐ z ∂μ, P.key n z ≠ P.key n x := by
      filter_upwards [hx n,hu n] with z h₁ h₂ hz
      exact h ⟨z,hz,h₁ hz.symm,h₂ (he.symm.trans hz.symm)⟩
    simpa only [ne_eq,not_not] using ae_iff.mp h'
  obtain ⟨z,_,ha,hb⟩ := hz
  filter_upwards [ha,hb] with y hy hv
  rw [abs_sub_comm] at hv
  exact (abs_sub_le _ (H (z,y)) _).trans (by linarith only [hy,hv])

/-- The set of selected futures, including the common
point for the empty prefix. -/
def pool (a : ℕ → K → X) (x₀ : X) :=
  insert x₀ (range fun p : ℕ × K => a p.1 p.2)

/-- Chosen mem. -/
theorem chosen_mem (P : Prefix X K) (μ : Measure X) (a : ℕ → K → X) (x₀ x : X) (m : ℕ) :
    P.chosen μ a x₀ x m ∈ pool a x₀ := by
  induction m with
  | zero => exact mem_insert _ _
  | succ m ih =>
    rw [chosen]
    split
    · exact ih
    · exact mem_insert_of_mem _ ⟨(m,P.key m x),rfl⟩

/-- One full set of pasts suffices for the entire
countable family and all prefix lengths. -/
theorem simultaneous {S : Set X} (hc : S.Countable)
    (h : ∀ x ∈ S, P.SectionBound μ ν H r x) :
    ∀ᵐ y ∂ν, ∀ x ∈ S, ∀ u ∈ S, ∀ n, P.key n x = P.key n u →
      P.live μ x n → |H (x,y)-H (u,y)| ≤ 2*r n := by
  rw [ae_ball_iff hc]
  intro x hx
  rw [ae_ball_iff hc]
  intro u hu
  rw [ae_all_iff]
  intro n
  by_cases he : P.key n x = P.key n u ∧ P.live μ x n
  · exact (compare (h x hx) (h u hu) he.1 he.2).mono fun _ hy _ _ => hy
  exact Eventually.of_forall fun _ h₁ h₂ => (he ⟨h₁,h₂⟩).elim

end Flows.Billiards3D.Section.Density.Prefix
