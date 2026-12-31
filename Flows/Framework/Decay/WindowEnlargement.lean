module

public import Flows.Framework.Decay.RecoveredFamily

/-! # Enlarging the observation intervals in the recovery sum -/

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
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {a b q d : ℝ}
namespace Profile

/-- Increasing the time radius.
The larger local supremum bounds every member of the smaller
family with the same test and window index. -/
theorem local_mono (w : Profile X Y) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) (hq : 0 ≤ Q) (hg : UnitLip g)
    (γ : ℝ) (i : ℕ) (t : ℝ) (hr : r ≤ R) :
    w.localWindow ψ o ν γ Q g i t r ≤ w.localWindow ψ o ν γ Q g i t R := by
  obtain ⟨_,_,hb⟩ := w.local_bounds ψ ho hn
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  rintro x (rfl|⟨u,s,hu,hs,rfl⟩)
  · exact local_nonneg _ _ _ _ _ _ _ _ _ _
  exact (hb Q hq γ g hg i t R).2 u hu s (hs.trans hr)

/-- Weighted observation sum.
The radius multiplier is independent of the level and window. -/
def windowSum (w : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M) (ν : Measure X)
    (γ Q : ℝ) (g : M → ℝ) (t q a R : ℝ) :=
  ∑' p : ℕ × ℕ, Real.exp (-a*(q+p.1+p.2)) *
    w.localWindow ψ o ν γ Q g p.2 t (R*(q+p.1))

omit [MeasurableSpace Y] [BorelSpace M] [MetricSpace M] in
/-- Sign of the weighted sum.
Both the exponential and the local supremum are nonnegative. -/
theorem windowSum_nonneg (w : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M) (ν : Measure X)
    (γ Q : ℝ) (g : M → ℝ) (t q a R : ℝ) :
    0 ≤ w.windowSum ψ o ν γ Q g t q a R :=
  tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (local_nonneg _ _ _ _ _ _ _ _ _ _)

/-- Monotonicity of the weighted sum.
The uniform local bound ensures summability at both radii. -/
theorem windowSum_mono (w : Profile X Y) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) (hQ : 0 ≤ Q) (hg : UnitLip g)
    (γ t : ℝ) (hq : 0 ≤ q) (ha : 0 < a) (hr : r ≤ R) :
    w.windowSum ψ o ν γ Q g t q a r ≤ w.windowSum ψ o ν γ Q g t q a R := by
  obtain ⟨B,_,hb⟩ := w.local_bounds ψ ho hn
  let W (D : ℝ) (k i : ℕ) := w.localWindow ψ o ν γ Q g i t (D*(q+k))
  have he (D : ℝ) := Recovery.double_sum (W := W D) (B := B) ha
    (fun k i => local_nonneg _ _ _ _ _ _ _ _ _ _)
    (fun k i => (hb Q hQ γ g hg i t _).1) q
  refine (he r).tsum_le_tsum (fun p => ?_) (he R)
  exact mul_le_mul_of_nonneg_left (w.local_mono ψ ho hn hQ hg γ p.2 t
    (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ q+p.1))) (Real.exp_pos _).le

end Profile
end
end Flows.Framework
