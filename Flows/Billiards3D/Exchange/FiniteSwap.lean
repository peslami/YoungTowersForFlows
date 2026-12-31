import Flows.Billiards3D.Exchange.LogEnds
import Flows.Billiards3D.Exchange.Coding
import Flows.Billiards3D.Endpoints.EndNull

/-! # Finite exchanges on the prescribed cylinder -/

open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

open Curvature Orbit
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {z w u x y : Orbit T} {β e C lam B c : ℝ} {n₀ N k n m : ℕ}

/-- An extension of one side of a finite crossing.
The lifted word is fixed on the full closed interval. -/
structure Swapped (w u : Orbit T) (n : ℕ) (x : Orbit T) : Prop where
  labels : Matches (splice w u) n x
  start : x.q (-(n:ℤ)) = w.q (-(n:ℤ))
  finish : x.q n = u.q n

/-- Sides. -/
theorem Swapped.sides (hx : Swapped w u n x) (hw : Protected w β e) (hu : Protected u β e)
    (h : EqOn w.ball u.ball (Icc 0 (4*(k:ℤ)))) (hn : 4*k ≤ n) :
    LeftEnd w x β e k n ∧ RightEnd u x β e n := by
  have hc := h (show (0:ℤ) ∈ Icc 0 (4*(k:ℤ)) by simp)
  have hl : EqOn x.ball w.ball (Icc (-(n:ℤ)) (4*(k:ℤ))) := by
    rintro i ⟨hi,hj⟩
    rw [hx.labels _ (inside_iff.mpr ⟨hi,by omega⟩)]
    rcases le_total i 0 with h'|h'
    · exact splice_left w u h'
    exact (splice_right hc h').trans (h ⟨h',hj⟩).symm
  have hr : EqOn x.ball u.ball (Icc 0 (n:ℤ)) := by
    rintro i ⟨hi,hj⟩
    exact (hx.labels _ (inside_iff.mpr ⟨by omega,hj⟩)).trans (splice_right hc hi)
  refine ⟨⟨literal_agreement (fun _ hi => (hl hi).symm),?_,hw.cosine⟩,
    ⟨literal_agreement (fun _ hi => (hr hi).symm),?_,hu.cosine⟩⟩
  · rw [dq,radial,radial,hx.start,hl (show -(n:ℤ) ∈ Icc (-(n:ℤ)) (4*(k:ℤ))
      by rw [mem_Icc]; omega),sub_self]
  rw [dq,radial,radial,hx.finish,hr (show (n:ℤ) ∈ Icc 0 (n:ℤ) by simp),sub_self]

/-- Canonical protected. -/
theorem canonical_protected (hw : Canonical z β n₀ N w) (hb : 0 ≤ β) :
    Protected w β (exp (-β*(n₀+1))) := hw.2.clearance hb

/-- Full future. -/
theorem full_future (hw : Canonical z β n₀ N w) (hu : Canonical z β n₀ N u)
    (h : Agree w u (Icc 0 m)) (hk : 4*k ≤ max N m) :
    EqOn w.ball u.ball (Icc 0 (4*(k:ℤ))) := by
  rintro i ⟨hi,hj⟩
  by_cases hi' : i ≤ N
  · have ht : i ∈ Icc (-(N:ℤ)) N := ⟨by omega,hi'⟩
    exact (hw.1 i ht).trans (hu.1 i ht).symm
  exact hw.literal hu (by simp) h ⟨hi,by omega⟩

/-- Finite comparison on every sufficiently long cylinder.
The constants precede the cylinder length and the agreement length. -/
def DensityBound (T : Table) (β : ℝ) (n₀ K : ℕ) (B c : ℝ) : Prop :=
  ∀ (N n m : ℕ), K ≤ N → max N m ≤ n → ∀ z w u x y : Orbit T,
    Canonical z β n₀ N w → Canonical z β n₀ N u → Agree w u (Icc 0 m) →
    Swapped w u n x → Swapped u w n y →
    endDensity w n * endDensity u n ≤
      (1+B*exp (-c*m)) * (endDensity x n * endDensity y n)

/-- The same estimate for small, large and zero agreement lengths. -/
theorem density_bound (hT : T.FiniteHorizon) (d : Control T) (hp : PairRates T C lam)
    (hb : 0 ≤ β) (hr : 24*β ≤ lam) (n₀ : ℕ) :
    ∃ (K : ℕ) (B c : ℝ), 0 < B ∧ 0 < c ∧ DensityBound T β n₀ K B c := by
  obtain ⟨D,H,hD,hd⟩ := terminal_decay d hp hb hr (exp_pos (-β*(n₀+1)))
  obtain ⟨B,c,hB,hc,h⟩ := finite_ratio hd (half_pos hp.positive) hD hT d
  refine ⟨4*(H+1),B,c,hB,hc,?_⟩
  intro N n m hN hn z w u x y hw hu ha hx hy
  let k := max N m / 4
  have hk : 4*k ≤ max N m := by unfold k; omega
  have hl : m ≤ 4*k+3 := by unfold k; omega
  have h₁ := canonical_protected hw hb
  have h₂ := canonical_protected hu hb
  have ht := full_future hw hu ha hk
  have h₃ := hx.sides h₁ h₂ ht (hk.trans hn)
  have h₄ := hy.sides h₂ h₁ ht.symm (hk.trans hn)
  exact h k n m (by unfold k; omega) (by unfold k; omega) (hk.trans hn) hl w u x y
    h₃.1 h₃.2 h₄.1 h₄.2

/-- Existence of the crossed finite segment in the prescribed lift. -/
theorem exchanged (S : Projection T M) (hT : T.FiniteHorizon) (d : Control T)
    (hp : PairRates T C lam) (hb : 0 < β) (hρ : 3*β ≤ rate d) (n₀ : ℕ) :
    ∃ K : ℕ, ∀ N n : ℕ, K ≤ N → 0 < n → ∀ z w u : Orbit T,
      Canonical z β n₀ N w → Canonical z β n₀ N u →
      ∃ p, Crossed (some n) w u p := by
  obtain ⟨K,_,_,h⟩ := exchange S hT d hp hb hρ (exp_pos (-β*(n₀+1)))
  refine ⟨K,?_⟩
  intro N n hN hn z w u hw hu
  have ha := hw.inQ.1.trans hu.inQ.1.symm
  obtain ⟨a,ha',hh⟩ := h w u (canonical_protected hw hb.le) (canonical_protected hu hb.le)
    (ha.mono (Icc_subset_Icc (by omega) (by omega)))
  have ht := (ha' 0 (by simp)).trans (hu.ball.trans hw.ball.symm)
  rw [translate_ball] at ht
  have hz : a = 0 := add_left_cancel ((congrArg Prod.snd ht).trans (add_zero _).symm)
  subst a
  have he : w.translate 0 = w := by
    apply eq_of_col
    funext i
    simp [translate,tshift,lattice_zero]
  rw [he] at hh
  obtain ⟨p,hp',_⟩ := hh (some n) (by intro m hm; cases hm; omega)
  exact ⟨p,hp'⟩

/-- Splice of halves. -/
theorem splice_of_halves (hw : Canonical z β n₀ N w) (hu : Canonical z β n₀ N u)
    (hx : Canonical z β n₀ N x) (hl : Agree w x (Iic 0)) (hr : Agree u x (Ici 0)) :
    x.ball = splice w u := by
  have h₁ := hw.literal hx (by simp) hl
  have h₂ := hu.literal hx (by simp) hr
  funext i
  by_cases hi : i ≤ 0
  · exact (h₁ hi).symm.trans (splice_left w u hi).symm
  exact (h₂ (le_of_not_ge hi)).symm.trans
    (splice_right (hw.ball.trans hu.ball.symm) (le_of_not_ge hi)).symm

/-- Uniform approximation of the exact exchange.
Only the window radius depends on the required accuracy. -/
theorem swapped_close (hT : T.FiniteHorizon) (S : Projection T M) (hp : PairRates T C lam)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ w u x y : Orbit T, Swapped w u n x →
      y.ball = splice w u → dist (x.point S 0) (y.point S 0) < ε := by
  have ho := offset_pos hT
  obtain ⟨K,h⟩ := small_word hp (le_rfl : (1:ℝ) ≤ 1)
    (by positivity : 0 < ε/(1+offset T)) 0
  refine ⟨K,?_⟩
  intro n hn w u x y hx hy
  have ha : Agree x y (Icc (-(K:ℤ)) K) := by
    apply literal_agreement
    rintro i ⟨hi,hj⟩
    exact (hx.labels i (inside_iff.mpr ⟨by omega,by omega⟩)).trans (congrFun hy i).symm
  have hs := h _ _ ha
  rw [one_mul,Real.exp_zero] at hs
  have hh : size x y < ε/(1+offset T) :=
    by linarith only [hs,show 0 < ε/(1+offset T) by positivity]
  exact (ha.projected (by simp : (0:ℤ) ∈ Icc (-(K:ℤ)) K) hT S).trans_lt
    ((lt_div_iff₀' (by positivity : 0 < 1+offset T)).mp hh)

end Flows.Billiards3D.Section.Polygon
