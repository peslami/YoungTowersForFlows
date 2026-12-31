module

public import Flows.Framework.Decay.RecoveryCancellation

/-! # Local bounds for the centered terms after recovery -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology

variable [MeasurableSpace Y] [MeasurableSpace M] {ψ : BorelFlow M} {o : X × Y → M}
    {ν : Measure X} {g : M → ℝ}
variable [MetricSpace X] [MetricSpace M] [BorelSpace M] {w : Profile X Y}
    {C c ξ t : ℝ}
namespace Profile

omit [MeasurableSpace Y] [BorelSpace M] [MetricSpace M] in
/-- Nonnegative local bound.
Every value in the defining set is nonnegative. -/
theorem local_nonneg (w : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M) (ν : Measure X)
    (γ Q : ℝ) (g : M → ℝ) (i : ℕ) (t r : ℝ) :
    0 ≤ w.localWindow ψ o ν γ Q g i t r := by
  exact Real.sSup_nonneg (by rintro x (rfl|⟨u,s,_,_,rfl⟩); exact le_rfl; exact abs_nonneg _)

/-- Uniform control of local suprema.
The bound is independent of the center and radius of the time
interval. A unit amplitude at any allowed time contributes to it. -/
theorem local_bounds (w : Profile X Y) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ Q : ℝ, 0 ≤ Q → ∀ γ g, UnitLip g → ∀ i t r,
      w.localWindow ψ o ν γ Q g i t r ≤ B ∧
      ∀ u : Profile X Y, u.Amplitude γ 1 → ∀ s : ℝ, |s-t| ≤ r →
        |u.centered w ψ o ν Q i s g| ≤ w.localWindow ψ o ν γ Q g i t r := by
  obtain ⟨B,hb,he⟩ := w.centered_bound ψ ho hn
  refine ⟨B,hb,fun Q hq γ g hg i t r => ?_⟩
  let S := insert (0 : ℝ) {x | ∃ (u : Profile X Y) (s : ℝ), u.Amplitude γ 1 ∧
    |s-t| ≤ r ∧ x = |u.centered w ψ o ν Q i s g|}
  have hu : B ∈ upperBounds S := by
    rintro x (rfl|⟨u,s,ha,_,rfl⟩)
    · exact hb.le
    have h := he Q hq i u γ ha s 1 g (hg.control.continuous one_pos).measurable
      (fun x => by simpa only [Real.norm_eq_abs] using hg.control.bound x)
    simpa using h
  exact ⟨csSup_le (show S.Nonempty from ⟨0,Or.inl rfl⟩) hu, fun u ha s hs =>
    le_csSup (show BddAbove S from ⟨B,hu⟩) (Or.inr ⟨u,s,ha,hs,rfl⟩)⟩

/-- Quadratic cost at one window.
All shifts from the recentering identity lie in the same time
interval. Sum their absolute coefficients against its supremum. -/
theorem Reference.local_bound (hw : w.Reference) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) (γ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ Q : ℝ, 0 ≤ Q → ∀ R : ℝ, 1 ≤ R →
      ∀ u : Profile X Y, u.Amplitude γ R → ∀ g, UnitLip g → ∀ i t,
        |u.centered w ψ o ν Q i t g| ≤ A*R^2*w.localWindow ψ o ν γ Q g i t R := by
  obtain ⟨A,ha,he⟩ := hw.recenter ψ ho hn γ
  obtain ⟨_,_,hl⟩ := w.local_bounds ψ ho hn
  refine ⟨A,ha,fun Q hq R hr u hu g hg i t => ?_⟩
  obtain ⟨n,m,a,d,v,hv,hd,eq⟩ := he R hr u hu i
  rw [eq Q t g 1 (hg.control.continuous one_pos).measurable
    (fun x => by simpa only [Real.norm_eq_abs] using hg.control.bound x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (local_nonneg _ _ _ _ _ _ _ _ _ _))
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  obtain ⟨_,ham,hs⟩ := hv k (Finset.mem_range.mp hk) j (Finset.mem_range.mp hj)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hl Q hq γ g hg i t R).2 _ ham _ (by simpa using hs))
    (abs_nonneg _)

end Profile
end
end Flows.Framework
