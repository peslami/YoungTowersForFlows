module

public import Flows.Framework.Sections.SectionCriterion

/-! # Absolute summability from estimates for the shifted series -/

@[expose] public section
open Set Function MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace Flows.Framework.SectionAgreement
variable {S : Type*} {f : S → S} {τ : S → ℝ} {p q : S} {lam B : ℝ}

/-- Ordinary shifted sums.
The bound concerns the limit of partial sums beginning at the indicated
hit. Absolute convergence is obtained from the bounds at all hits. -/
def FlightBounds (f : S → S) (τ : S → ℝ) (p q : S) (lam B : ℝ) : Prop :=
  ∀ n : ℕ, ∃ a : ℝ,
    Tendsto (fun N => ∑ j ∈ Finset.range N, roofDiff f τ p q (n+j)) atTop (𝓝 a) ∧
      |a| ≤ B * exp (-lam*n)

/-- Successive tails.
Subtracting two consecutive limits recovers one roof difference. -/
theorem consecutive {w a : ℕ → ℝ}
    (h : ∀ n, Tendsto (fun N => ∑ j ∈ Finset.range N, w (n+j)) atTop (𝓝 (a n))) (n : ℕ) :
    w n = a n - a (n+1) := by
  have h₁ := (h n).comp (tendsto_add_atTop_nat 1)
  have h₂ := (h (n+1)).add (tendsto_const_nhds (x := w n))
  have he : a n = a (n+1) + w n := by
    apply tendsto_nhds_unique h₁
    refine h₂.congr' (Eventually.of_forall fun N => ?_)
    simp only [comp_apply,Finset.sum_range_succ' (fun j => w (n+j)),Nat.add_zero,
      Nat.add_assoc,Nat.add_comm 1]
  exact sub_eq_iff_eq_add'.mpr he |>.symm

/-- Absolute convergence of the series of flight differences.
The limit at the initial hit agrees with the sum over the natural numbers. -/
theorem FlightBounds.sums (h : FlightBounds f τ p q lam B) (hl : 0 < lam) :
    Summable (roofDiff f τ p q) ∧ |roofSum f τ p q| ≤ B := by
  choose a ha hb using h
  have hs : Summable a := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (exp_pos (-lam)).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))).mul_left B) (fun n => ?_)
    rw [norm_eq_abs,← exp_nat_mul,mul_comm (n : ℝ)]
    exact hb n
  have hw : Summable (roofDiff f τ p q) :=
    (hs.sub ((summable_nat_add_iff 1).mpr hs)).congr fun n => (consecutive ha n).symm
  have ht : roofSum f τ p q = a 0 :=
    tendsto_nhds_unique hw.hasSum.tendsto_sum_nat (by simpa using ha 0)
  refine ⟨hw,?_⟩
  rw [ht]
  simpa using hb 0

variable {X Y : Type*} [MeasurableSpace S] {A : SectionAgreement S}
    {D : A.Product X Y} {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M} {P : SectionMap ψ S} {g : S → S} {C : ℝ}

/-- Both alignments from the original contraction estimates.
Use the compact chart for the diameter. The unstable
sum starts at the preceding hit and reverses the two points. -/
theorem Product.flights (hl : 0 < lam) (hc : 0 ≤ C) (hm : Measurable g) (hi : LeftInverse g P.f)
    (hd : ∀ p q, dist (P.embed (D.point p)) (P.embed (D.point q)) ≤ B)
    (hs : ∀ x y v, FlightBounds P.f P.τ (D.point (x,y)) (D.point (x,v)) lam
      (C*dist (P.embed (D.point (x,y))) (P.embed (D.point (x,v)))))
    (hu : ∀ y x z, FlightBounds g P.τ (g (D.point (z,y))) (g (D.point (x,y))) lam
      (C*dist (P.embed (D.point (x,y))) (P.embed (D.point (z,y))))) :
    D.Flights P g (C*B) ∧ ∀ y x z, |D.backwardTime P g y x z| ≤
      C*dist (P.embed (D.point (x,y))) (P.embed (D.point (z,y))) := by
  refine ⟨⟨hm,hi,?_,?_⟩,fun y x z => ((hu y x z).sums hl).2⟩
  · intro x y v
    obtain ⟨h₁,h₂⟩ := (hs x y v).sums hl
    exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left
      (hd (x,y) (x,v)) hc)⟩
  intro y x z
  obtain ⟨h₁,h₂⟩ := (hu y x z).sums hl
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left
    (hd (x,y) (z,y)) hc)⟩

end Flows.Framework.SectionAgreement
