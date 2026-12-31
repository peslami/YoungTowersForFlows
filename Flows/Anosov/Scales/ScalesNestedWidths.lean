module

public import Flows.Anosov.Scales.ScalesPairPassages

/-! # Widths on nested bands -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n m : ℕ} {l l' x y C : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

variable {D : Band P m l} {E : Band P' m l'}

/-- Nested bands.
Specify containment and the order of the passage times. -/
structure Within (Q : Band P n l) (D : Band P m l) : Prop where
  time : n ≤ m
  chart : D.U.b = Q.U.b
  horizontal : Icc D.a D.b ⊆ Icc Q.a Q.b
  bottom : D.c = Q.c
  top : D.d = Q.d

/-- Comparison of ratios.
Use both inequalities in each width comparison. -/
theorem Comparable.bounds {K a b c d u v : ℝ}
    (h : Comparable K a b) (h' : Comparable K c d) (hK : 0 < K)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : u*b ≤ d) (hd' : d ≤ v*b) :
    (u / K^2)*a ≤ c ∧ c ≤ (K^2*v)*a := by
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc
      _ ≤ u*(K*b) := mul_le_mul_of_nonneg_left h.1 hu
      _ = K*(u*b) := by ring
      _ ≤ K*(K*c) := mul_le_mul_of_nonneg_left (hd.trans h'.2) hK.le
      _ = _ := by ring
  exact h'.1.trans ((mul_le_mul_of_nonneg_left
    (hd'.trans (mul_le_mul_of_nonneg_left h.2 hv)) hK.le).trans_eq (by ring))

/-- Time increments.
Separate the expansion and contraction during the extra steps. -/
theorem increments (A : Flow M) (p : M) (hn : n ≤ m) :
    A.un (-m) (A.act m p) = A.un (-((m-n:ℕ) : ℝ)) (A.act m p) * A.un (-n) (A.act n p) ∧
    A.st m p = A.st (m-n:ℕ) (A.act n p) * A.st n p := by
  have he : -((m-n:ℕ) : ℝ) + m = n := by rw [Nat.cast_sub hn]; ring
  have hf : -(n:ℝ) + -((m-n:ℕ) : ℝ) = -m := by rw [Nat.cast_sub hn]; ring
  constructor
  · have ha := A.factor_add A.unstable_line
      (fun s x v => (A.invariant s x v).2.mp) (-n) (-((m-n:ℕ) : ℝ)) (A.act m p)
    rw [hf,A.add,he,mul_comm] at ha
    exact ha
  have ha := A.factor_add A.stable_line
    (fun s x v => (A.invariant s x v).1.mp) (m-n:ℕ) n p
  rw [show ((m-n:ℕ) : ℝ) + n = m by rw [Nat.cast_sub hn]; ring] at ha
  exact ha

/-- Nested widths.
Estimate both short sides by exponential bounds in the extra duration. -/
theorem nested_widths (P : Parameters A) (hl : 0 < l) :
    ∃ L B H b : ℝ, 0 < L ∧ 0 < B ∧ 0 < H ∧ 0 < b ∧
    ∀ n m (Q : Band P n l) (D : Band P m l), Within Q D →
    ∀ (R : Band P' n l') (E : Band P' m l'), Paired Q R → Paired D E →
      let k := ((m-n:ℕ) : ℝ)
      L * exp (-(B*k)) * (Q.b-Q.a) ≤ D.b-D.a ∧
      D.b-D.a ≤ H * exp (-(b*k)) * (Q.b-Q.a) ∧
      L * exp (-(B*k)) * (R.b-R.a) ≤ E.b-E.a ∧
      E.b-E.a ≤ H * exp (-(b*k)) * (R.b-R.a) := by
  obtain ⟨K,hK,h⟩ := intrinsic_widths P hl
  obtain ⟨C,c,a,b,hC,hc,ha,hb,ht⟩ := A.strong_rates
  refine ⟨c/K^2,b,K^2*C,a,by positivity,hb,by positivity,ha,?_⟩
  intro n m Q D hd R E hq he k
  have hx := left_mem_Icc.mpr D.hor.le
  have hy := left_mem_Icc.mpr D.ver.le
  have hy' : D.c ∈ Icc Q.c Q.d := by rw [hd.bottom]; exact left_mem_Icc.mpr Q.ver.le
  obtain ⟨h₁,h₂⟩ := h n Q D.a (hd.horizontal hx) D.c hy'
  obtain ⟨h₃,h₄⟩ := h m D D.a hx D.c hy
  let p := disk Q.U.b (D.a,D.c)
  obtain ⟨hu,hs⟩ := increments A p hd.time
  rw [he.widths.2,hd.chart,show D.d-D.c = Q.d-Q.c by rw [hd.top,hd.bottom]] at h₄
  rw [hd.chart] at h₃
  rw [hq.widths.2] at h₂
  have hp : 0 ≤ A.un (-n) (A.act n p) := (A.factor_pos A.unstable_line _ _).le
  have ht' : 0 ≤ A.st n p * (Q.d-Q.c) :=
    mul_nonneg (A.factor_pos A.stable_line _ _).le (sub_nonneg.mpr Q.ver.le)
  obtain ⟨_,_,_,_,hg,hg'⟩ := ht (m-n) (A.act m p)
  obtain ⟨_,hf,hf',_⟩ := ht (m-n) (A.act n p)
  have hx' := h₁.bounds h₃ hK (by positivity) (by positivity)
    ((mul_le_mul_of_nonneg_right hg hp).trans_eq hu.symm)
    (hu.trans_le (mul_le_mul_of_nonneg_right hg' hp))
  have hv : A.st m p * (Q.d-Q.c) = A.st (m-n:ℕ) (A.act n p) * (A.st n p * (Q.d-Q.c)) :=
    by rw [hs,mul_assoc]
  have hy'' := h₂.bounds h₄ hK (by positivity) (by positivity)
    ((mul_le_mul_of_nonneg_right hf ht').trans_eq hv.symm)
    (hv.trans_le (mul_le_mul_of_nonneg_right hf' ht'))
  simp only [neg_mul,← div_mul_eq_mul_div,← mul_assoc] at hx' hy''
  exact ⟨hx'.1,hx'.2,hy''⟩

end Flows.Anosov.Scales
