import Flows.Billiards3D.Exchange.Coded

/-! # Long words at a center with no short returns -/

open Set Billiard3D Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}
    {w z : Orbit T} {β C lam : ℝ} {n₀ N : ℕ}

/-- Point shift. -/
theorem point_shift (w : Orbit T) (S : Projection T M) (i : ℤ) :
    (w.shift i).point S 0 = w.point S i := by
  change S.project (T.flow _ (w.col (i+0))) = S.project (T.flow _ (w.col i))
  rw [add_zero]

/-- A nonreturn is witnessed by a finite word. -/
theorem differs (hT : T.FiniteHorizon) (hp : PairRates T C lam) {n : ℕ}
    (h : z.point S n ≠ z.point S 0) :
    ∃ m : ℕ, ¬Agree z (z.shift n) (Icc (-(m:ℤ)) m) := by
  let d := dist (z.point S 0) (z.point S n)
  have hd : 0 < d := dist_pos.mpr (Ne.symm h)
  have ho := offset_pos hT
  obtain ⟨m,hm⟩ := Polygon.small_word hp (le_rfl : (1:ℝ) ≤ 1)
    (by positivity : 0 < d/(1+offset T)) 0
  refine ⟨m,fun ha => ?_⟩
  have hs := hm _ _ ha
  rw [one_mul,exp_zero] at hs
  have hh : Polygon.size z (z.shift n) < d/(1+offset T) :=
    by linarith only [hs,show 0 < d/(1+offset T) by positivity]
  have he := ha.projected (by simp : (0:ℤ) ∈ Icc (-(m:ℤ)) m) hT S
  rw [point_shift] at he
  exact (lt_irrefl d) (he.trans_lt ((lt_div_iff₀' (by positivity : 0 < 1+offset T)).mp hh))

/-- Spacing for all sufficiently long words.
The threshold is chosen for the center and the prescribed return bound.
It applies to every trajectory with this central word. -/
theorem spacing (hT : T.FiniteHorizon) (hp : PairRates T C lam) (k : ℕ)
    (hz : ∀ n : ℕ, 1 ≤ n → n ≤ k → z.point S n ≠ z.point S 0) :
    ∀ᶠ N : ℕ in atTop, ∀ w : Orbit T, Agree w z (Icc (-(N:ℤ)) N) →
      ∀ n : ℕ, 1 ≤ n → Agree (w.shift n) z (Icc (-(N:ℤ)) N) → k < n := by
  have hs : ∀ᶠ N : ℕ in atTop, ∀ n ∈ Icc 1 k, ∀ w : Orbit T,
      Agree w z (Icc (-(N:ℤ)) N) → ¬Agree (w.shift n) z (Icc (-(N:ℤ)) N) := by
    refine (eventually_all_finite (finite_Icc _ _)).mpr (fun n hn => ?_)
    obtain ⟨m,hm⟩ := differs hT hp (hz n hn.1 hn.2)
    filter_upwards [eventually_ge_atTop (m+n)] with N hN w hw h
    apply hm
    refine (h.symm.mono ?_).trans (hw.shift n ?_)
    · intro i hi
      rw [mem_Icc] at hi ⊢
      omega
    intro i hi
    rw [mem_Icc] at hi ⊢
    omega
  filter_upwards [hs] with N hN w hw n hn h
  exact lt_of_not_ge (fun hle => hN n ⟨hn,hle⟩ w hw h)

/-- The long cylinders have a product. -/
theorem product_words (h : Polygon.Exchange S β (exp (-β*(n₀+1)))) (hb : 0 ≤ β) :
    ∀ᶠ N : ℕ in atTop, ∀ z : Orbit T, ProductWords z β n₀ N := by
  obtain ⟨n,_,_,hh⟩ := h.inQ hb
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop (2*n₀)] with N hn hN z w u hw hu
  obtain ⟨v,hv,h₁,h₂,_,_⟩ := hh N hn hN z w u hw hu
  exact ⟨v,hv,h₁,h₂⟩

end Flows.Billiards3D.Section.Orbit
namespace Flows.Billiards3D.Section.Block

/-- Return spacing in a product cylinder.
The extra spacing may be prescribed before choosing the central word. -/
def Spaced {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} (A : Block S) (k : ℕ) : Prop :=
  A.Q3 ∧ ∀ p (n : ℕ), 1 ≤ n → (A.orbitAt p).point S n ∈ A.Q → k ≤ n

end Flows.Billiards3D.Section.Block
namespace Flows.Billiards3D.Section.Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}
    {w z : Orbit T} {β C lam : ℝ} {n₀ N : ℕ}

/-- A positive cylinder with a prescribed spacing. -/
theorem spaced_block [BorelSpace M] (hT : T.FiniteHorizon) (hp : PairRates T C lam)
    (hx : Polygon.Exchange S β (exp (-β*(n₀+1)))) (hb : 0 ≤ β) (k : ℕ)
    (hz : ∀ n : ℕ, 1 ≤ n → n ≤ k → z.point S n ≠ z.point S 0)
    (hpos : ∀ N, 0 < flat S (cylinder S z β n₀ N)) :
    ∀ᶠ N : ℕ in atTop, ∃ d : Coded S z β n₀ N C lam, d.block.Spaced k := by
  filter_upwards [spacing hT hp k hz, product_words hx hb] with N hN h
  let d : Coded S z β n₀ N C lam := ⟨hT,hp,hb,h z,hpos N⟩
  exact ⟨d,d.q3,fun p n hn hh => (hN _ (d.inQ p).1 n hn ((d.visited _ _).mp hh).1).le⟩

end Flows.Billiards3D.Section.Orbit
end
