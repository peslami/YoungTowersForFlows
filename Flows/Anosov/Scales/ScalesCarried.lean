module

public import Flows.Anosov.Scales.ScalesUnstableJoin

/-! # Carrying one interval to another passage -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {m n : ℕ} {l l' H K i j a b x y : ℝ} {J : Set ℝ}
    {D : Band P m l} {Q : Band P n l'}

/-- Carried interval.
Specify a subinterval in the first passage and its projected image in the second. -/
structure Carried (D : Band P m l) (Q : Band P n l') (H K i j : ℝ) (J : Set ℝ)
    (a b : ℝ) : Prop where
  order : a < b
  inside : Icc a b ⊆ Icc D.a D.b
  width : j-i ≤ K * |coord D.S.f m b - coord D.S.f m a|
  anchor : ∀ y ∈ Icc D.c D.d, ∃ u ∈ Icc Q.a Q.b, ∃ v ∈ Icc Q.c Q.d,
    ∃ τ : ℝ, |τ| ≤ H ∧ disk Q.U.b (u,v) = A.act τ (A.act m (disk D.U.b (a,y)))
  value : ∀ z ∈ Icc D.c D.d, ∀ t ∈ Icc D.c D.d, ∃ u ∈ J, ∃ v ∈ J,
    |(A.coefficients D.U.b).time a b z t| = |(A.coefficients Q.U.b).time i j u v|

/-- Width of the image.
Estimate the carried width by the initial expansion. -/
theorem carried_width (P : Parameters A) (hk : 0 < K) :
    ∃ C > 0, ∀ m n (D : Band P m l) (Q : Band P n l'),
      ∀ H i j J a b, Carried D Q H K i j J a b →
      ∀ y ∈ Icc D.c D.d, j-i ≤ C * (A.un m (disk D.U.b (a,y)) * (b-a)) := by
  obtain ⟨L,hL,h⟩ := horizontal_width (l := l) P
  refine ⟨K*L,mul_pos hk hL,?_⟩
  intro m n D Q H i j J a b hc y hy
  rw [mul_assoc]
  exact hc.width.trans (mul_le_mul_of_nonneg_left
    (h m D a (hc.inside (left_mem_Icc.mpr hc.order.le)) y hy a b hc.order hc.inside).1 hk.le)

/-- Bounded flight time.
Apply a uniform expansion bound on the given time window. -/
theorem carried_window (P : Parameters A) (hk : 0 < K) (T : ℝ) :
    ∃ C > 0, ∀ m n (D : Band P m l) (Q : Band P n l'), (m : ℝ) ≤ T →
      ∀ H i j J a b, Carried D Q H K i j J a b → j-i ≤ C * (b-a) := by
  obtain ⟨L,hL,h⟩ := carried_width (l := l) (l' := l') P hk
  obtain ⟨C,hC,hc⟩ := unstable_bounded A T
  refine ⟨L*C,mul_pos hL hC,?_⟩
  intro m n D Q hm H i j J a b hw
  rw [mul_assoc]
  exact (h m n D Q H i j J a b hw D.c (left_mem_Icc.mpr D.ver.le)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc _ hm _)
      (sub_nonneg.mpr hw.order.le)) hL.le)

/-- Composed expansion.
Use a single unstable factor for the two consecutive flights. -/
theorem carried_expansion (P : Parameters A) (hk : 0 < K) (H : ℝ) :
    ∃ C > 0, ∀ m n (D : Band P m l) (Q : Band P n l'),
      ∀ i j J a b, Carried D Q H K i j J a b → i < j → Icc i j ⊆ Icc Q.a Q.b →
      ∀ y ∈ Icc D.c D.d,
        |coord Q.S.f n j - coord Q.S.f n i| ≤ C * ((b-a) * A.un (↑(m+n:ℕ)) (disk D.U.b (a,y))) := by
  obtain ⟨C,hC,h⟩ := carried_width (l := l) (l' := l') P hk
  obtain ⟨L,hL,hq⟩ := horizontal_width (l := l') P
  obtain ⟨G,hG,hg⟩ := unstable_join A H
  refine ⟨L*C*G,by positivity,?_⟩
  intro m n D Q i j J a b hc hij hi y hy
  obtain ⟨u,hu,v,hv,τ,hτ,he⟩ := hc.anchor y hy
  let p := disk D.U.b (a,y)
  have hj : A.un n (disk Q.U.b (u,v)) * A.un m p ≤ G * A.un (m+n : ℝ) p := by
    rw [he]
    exact hg m n p τ hτ
  have hw := sub_nonneg.mpr hc.order.le
  calc
    _ ≤ L * (A.un n (disk Q.U.b (u,v)) * (j-i)) := (hq n Q u hu v hv i j hij hi).1
    _ ≤ L * (A.un n (disk Q.U.b (u,v)) * (C * (A.un m p * (b-a)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h m n D Q H i j J a b hc y hy)
        (A.factor_pos A.unstable_line _ _).le) hL.le
    _ = (L*C*(b-a)) * (A.un n (disk Q.U.b (u,v)) * A.un m p) := by ring
    _ ≤ (L*C*(b-a)) * (G * A.un (m+n : ℝ) p) := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = _ := by rw [Nat.cast_add]; unfold p; ring

end Flows.Anosov.Scales
