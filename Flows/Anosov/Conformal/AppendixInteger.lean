module

public import Flows.Anosov.Conformal.AppendixConformal

/-! # Integer-time balls and the intrinsic distance test -/

@[expose] public section
open Set Filter MeasureTheory Real Function Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {φ : M → ℝ} {α K a R P r σ t : ℝ}

/-- Sums of time-one integrals. Each integer summand is
the integral on the corresponding unit interval. -/
theorem integer_integral (A : Flow M) (hφ : Continuous φ) (p : M) (n : ℕ) :
    (∑ k ∈ Finset.range n, Visits.total A φ 1 (A.act k p)) = Visits.total A φ n p := by
  induction n with
  | zero => simp [Visits.total]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ,Visits.total_add _ hφ]

namespace LeafDistance
variable {D : LeafDistance A X a} {L δ τ J : ℝ} {V : X → Set X} {d' : M → M → ℝ}

/-- Local strong plaques. Uniform inner and outer
sizes, unit-time stretch and comparison to ambient chords. -/
structure Plaques (D : LeafDistance A X a) (V : X → Set X) (τ δ L : ℝ) : Prop where
  inner : ∀ p q, dist p q < τ → q ∈ V p
  outer : ∀ p q, q ∈ V p → dist p q < δ
  step : ∀ k : ℕ, ∀ p q, D.d (k+1) p q ≤ L * D.d k p q
  chord : ∀ k : ℕ, ∀ p q, D.d k p q < δ →
    D.d k p q ≤ 2 * dist (A.act k (D.point p)) (A.act k (D.point q))

/-- Auxiliary ambient metric. Comparison with the
original ambient distance suffices for rescaling the radii. -/
structure ComparableMetric (d' : M → M → ℝ) (J : ℝ) : Prop where
  pos : 0 < J
  upper : ∀ p q, d' p q ≤ J * dist p q
  lower : ∀ p q, dist p q ≤ J * d' p q

/-- Discrete family. Only centers in V p are allowed.
At each center q test on the plaque V q, from time zero through n−1. -/
def discrete (D : LeafDistance A X a) (V : X → Set X) (d' : M → M → ℝ)
    (φ : M → ℝ) (P r : ℝ) (p : X) : TimedCover X (V p × ℕ) where
  ball i := {y | y ∈ V i.1.val ∧ ∀ k : ℕ, k < i.2 →
    d' (A.act k (D.point i.1.val)) (A.act k (D.point y)) < r}
  time i := i.2
  logCost i := (∑ k ∈ Finset.range i.2, Visits.total A φ 1 (A.act k (D.point i.1.val))) -
    (i.2:ℝ)*P

/-- Intrinsic distances along discrete arcs. The unit-time
stretch keeps the next pair within the range of the chord comparison. -/
theorem Plaques.intrinsic (h : D.Plaques V τ δ L) (hl : 0 < L) (hs : 2*L*r < δ)
    {p q : X} (hq : q ∈ V p) {n : ℕ} (hn : 1 ≤ n)
    (ht : ∀ k : ℕ, k < n → dist (A.act k (D.point p)) (A.act k (D.point q)) < r) :
    (∀ k : ℕ, k < n → D.d k p q < 2*r) ∧ D.d n p q < 2*L*r := by
  have hh (k : ℕ) (hk : k < n) : D.d k p q < 2*r := by
    apply lt_of_le_of_lt (h.chord k p q _) (mul_lt_mul_of_pos_left (ht k hk) (by norm_num))
    induction k with
    | zero => simpa [D.initial] using h.outer p q hq
    | succ k ih =>
      rw [Nat.cast_succ]
      have h₁ := h.chord k p q (ih (by omega))
      have h₂ := h₁.trans_lt (mul_lt_mul_of_pos_left (ht k (by omega)) (by norm_num : (0:ℝ)<2))
      exact (h.step k p q).trans_lt ((mul_lt_mul_of_pos_left h₂ hl).trans
        (by linarith only [hs]))
  refine ⟨hh,?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.cast_succ]
  exact (h.step k p q).trans_lt ((mul_lt_mul_of_pos_left (hh k (by omega)) hl).trans_eq
    (by ring))

/-- Small discrete balls. At a sufficiently small radius
each discrete ball lies in the terminal ball with the same duration. -/
theorem Plaques.discrete_subset (h : D.Plaques V τ δ L) (hl : 0 < L)
    (hd : ComparableMetric d' J) (hr : 0 < r) (hs : r < δ)
    (φ : M → ℝ) (P : ℝ) (p : X) (q : V p) (n : ℕ) (hn : 1 ≤ n) :
    (D.discrete V d' φ P (r/(4*L)/J) p).ball (q,n) ⊆ (D.family φ P r).ball (q.val,n) := by
  rintro y ⟨hy,ht⟩
  have he : 2*L*(r/(4*L)) < r := by field_simp; linarith
  refine (h.intrinsic hl (he.trans hs) hy hn (fun k hk => ?_)).2.trans he
  exact (hd.lower _ _).trans_lt ((mul_lt_mul_of_pos_left (ht k hk) hd.pos).trans_eq
    (mul_div_cancel₀ _ hd.pos.ne'))

end LeafDistance
end Flows.Anosov.Flow
