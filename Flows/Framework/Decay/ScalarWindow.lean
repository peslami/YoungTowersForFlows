module

public import Flows.Framework.Decay.ScalarCentered

/-! # Local suprema with one fixed complex test -/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework
noncomputable section
variable {M : Type*} [MetricSpace M] {g : M → ℂ}

/-- Complex unit Lipschitz test.
The supremum and Lipschitz bounds have sum at most one. -/
def ComplexUnitLip (g : M → ℂ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧ (∀ p, ‖g p‖ ≤ a) ∧
    ∀ p q, ‖g p - g q‖ ≤ b * dist p q

/-- Projected unit Lipschitz tests.
Each component inherits the same two constants. -/
theorem ComplexUnitLip.parts (h : ComplexUnitLip g) :
    UnitLip (fun p => (g p).re) ∧ UnitLip (fun p => (g p).im) := by
  obtain ⟨a,b,ha,hb,hs,hf,hv⟩ := h
  refine ⟨⟨a,b,ha,hb,hs,fun p => (Complex.abs_re_le_norm _).trans (hf p),?_⟩,
    ⟨a,b,ha,hb,hs,fun p => (Complex.abs_im_le_norm _).trans (hf p),?_⟩⟩
  · intro p q
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hv p q)
  intro p q
  rw [← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (hv p q)

namespace Profile
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] [BorelSpace M] {o : X × Y → M} {ν : Measure X}
    (w : Profile X Y) (ψ : BorelFlow M) {Q : ℝ}

/-- Local supremum for a complex test.
Only the plaque, amplitude and time vary inside the supremum. -/
def complexWindow (w : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M) (ν : Measure X)
    (γ Q : ℝ) (g : M → ℂ) (i : ℕ) (t r : ℝ) : ℝ :=
  sSup (insert (0 : ℝ) {x | ∃ (u : ComplexProfile X Y) (s : ℝ), u.Amplitude γ 1 ∧
    |s-t| ≤ r ∧ x = ‖u.centered w ψ o ν Q i s g‖})

omit [MeasurableSpace Y] [BorelSpace M] [MetricSpace M] in
/-- Nonnegative local supremum.
Zero is included for empty intervals. -/
theorem complexWindow_nonneg (o : X × Y → M) (ν : Measure X)
    (γ Q : ℝ) (g : M → ℂ) (i : ℕ) (t r : ℝ) :
    0 ≤ w.complexWindow ψ o ν γ Q g i t r :=
  Real.sSup_nonneg (by rintro x (rfl|⟨u,s,_,_,rfl⟩); exact le_rfl; exact norm_nonneg _)

/-- Comparison of local suprema.
Every real amplitude can be tested against both components at the same time.
The complex supremum is bounded uniformly over all intervals. -/
theorem complexWindow_bounds (ho : Measurable o) (hn : ν univ = 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ Q : ℝ, 0 ≤ Q → ∀ γ g, ComplexUnitLip g → ∀ i t r,
      w.complexWindow ψ o ν γ Q g i t r ≤ B ∧
      w.localWindow ψ o ν γ Q (fun x => (g x).re) i t r ≤ w.complexWindow ψ o ν γ Q g i t r ∧
      w.localWindow ψ o ν γ Q (fun x => (g x).im) i t r ≤ w.complexWindow ψ o ν γ Q g i t r := by
  obtain ⟨B,hB,h⟩ := w.local_bounds ψ ho hn
  refine ⟨4*B,by positivity,fun Q hQ γ g hg i t r => ?_⟩
  let S := insert (0 : ℝ) {x | ∃ (u : ComplexProfile X Y) (s : ℝ), u.Amplitude γ 1 ∧
    |s-t| ≤ r ∧ x = ‖u.centered w ψ o ν Q i s g‖}
  have hu : 4*B ∈ upperBounds S := by
    rintro x (rfl|⟨u,s,ha,hs,rfl⟩)
    · positivity
    have h₁ := h Q hQ γ _ hg.parts.1 i t r
    have h₂ := h Q hQ γ _ hg.parts.2 i t r
    exact ComplexProfile.centered_bound ha (fun v hv => (h₁.2 v hv s hs).trans h₁.1)
      (fun v hv => (h₂.2 v hv s hs).trans h₂.1)
  have he (v : Profile X Y) (hv : v.Amplitude γ 1) (s : ℝ) (hs : |s-t| ≤ r) :
      ‖(ComplexProfile.ofReal v).centered w ψ o ν Q i s g‖ ≤ w.complexWindow ψ o ν γ Q g i t r :=
    le_csSup (show BddAbove S from ⟨_,hu⟩)
      (Or.inr ⟨_,s,ComplexProfile.ofReal_amplitude hv,hs,rfl⟩)
  refine ⟨csSup_le (show S.Nonempty from ⟨0,Or.inl rfl⟩) hu,
    csSup_le ⟨0,Or.inl rfl⟩ ?_,csSup_le ⟨0,Or.inl rfl⟩ ?_⟩
  · rintro x (rfl|⟨u,s,ha,hs,rfl⟩)
    · exact w.complexWindow_nonneg ψ o ν γ Q g i t r
    exact (ComplexProfile.centered_real u w ψ o ν Q i s g).1.trans (he u ha s hs)
  rintro x (rfl|⟨u,s,ha,hs,rfl⟩)
  · exact w.complexWindow_nonneg ψ o ν γ Q g i t r
  exact (ComplexProfile.centered_real u w ψ o ν Q i s g).2.trans (he u ha s hs)

end Profile
end
end Flows.Framework
