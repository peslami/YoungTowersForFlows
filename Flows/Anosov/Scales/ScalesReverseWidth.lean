module

public import Flows.Anosov.RelativeMotion.ScalesReverseLabels
public import Flows.Anosov.Scales.ScalesReverseFactor
public import Flows.Anosov.RelativeMotion.RelativeTerminalWidth

/-! # The stable width after time reversal -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n m : ℕ} {l l' x y C : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

variable {η : ℝ}

/-- Stable width.
Compare the image length to intrinsic contraction. -/
theorem stable_widths (P : Parameters A) :
    ∃ K > 0, ∀ l n (Q : Band P n l), ∀ x ∈ Icc Q.a Q.b, ∀ y ∈ Icc Q.c Q.d,
      let p := disk Q.U.b (x,y)
      Comparable K |coord Q.S.g n Q.d - coord Q.S.g n Q.c| (A.st n p * (Q.d-Q.c)) := by
  obtain ⟨K,hK,h⟩ := derivatives (l := 0) P
  refine ⟨exp P.osc*K,by positivity,?_⟩
  intro l n Q x hx y hy p
  let E : Band P n 0 := ⟨Q.U,Q.R,Q.S,Q.track,Q.a,Q.b,Q.c,Q.d,Q.hor,Q.ver,
    Q.first,Q.second,Q.inner,Q.stable,abs_nonneg _⟩
  obtain ⟨_,_,hs,hs'⟩ := h n E x hx y hy
  obtain ⟨hf,hg⟩ := P.regular Q.track
  have ht := P.widths Q.U n Q.R Q.S Q.track
  have h₂ := (Passage.distortion hf hg P.rate P.length
    (fun _ hk => (ht _ hk.le).1) (fun _ hk => (ht _ hk.le).2) le_rfl).2
  have hb := width hg Q.ver Q.second (Q.second hy) h₂
  exact Comparable.length ⟨hs,hs'⟩ hK.le (sub_nonneg.mpr Q.ver.le) hb

/-- Shift of the lifted arc.
Express the exchanged reference arc using a bounded correction. -/
theorem Margins.arc_shift (h : Margins Q η) (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d) :
    let V := exchange (Q.S.W n)
    ∃ τ : ℝ, |τ| ≤ 2 ∧
      arc V (coord Q.S.g n Q.c) (coord Q.S.f n x) (coord Q.S.g n y) =
        A.act τ (A.act n (disk Q.U.b (x,y))) := by
  intro V
  let f := coord Q.S.f n x
  let g := coord Q.S.g n
  have hg (z : ℝ) (hz : z ∈ Icc Q.c Q.d) : (g z,f) ∈ closedBall (0:ℝ × ℝ) (2*V.r) :=
    V.toWindow.closed ⟨subset_closure (h.vertical (mem_image_of_mem _ hz)),
      subset_closure (h.horizontal (mem_image_of_mem _ hx))⟩
  obtain ⟨hu,ha⟩ := V.short _ (hg _ (left_mem_Icc.mpr Q.ver.le)) _ (hg _ hy)
  let t := arcTime V (g Q.c) f (g y)
  have ht : |t| < 1 := ha
  have hw : |Q.height x y| < 1 := lt_of_lt_of_le (h.height x hx y hy).2 Q.U.size
  refine ⟨-t + -Q.height x y,(abs_add_le _ _).trans ?_,?_⟩
  · rw [abs_neg,abs_neg]
    linarith
  have hk : arc V (g Q.c) f (g y) = A.backward.act t (Q.terminal x y) :=
    V.adapted.2.2.2.1 _ _ hu.toInside.last
  rw [hk,backward_act,Q.terminal_shift hx hy,A.add]

/-- Reversed width.
Cancel the forward stable factor against reversed unstable expansion. -/
theorem reverse_width (P : Parameters A) :
    ∃ D > 0, ∀ l n (Q : Band P n l), ∀ η, Margins Q η → ∀ x ∈ Icc Q.a Q.b,
      let V := exchange (Q.S.W n)
      let g := coord Q.S.g n
      ∀ p ∈ arc V (g Q.c) (coord Q.S.f n x) '' (g '' Icc Q.c Q.d),
        |g Q.d - g Q.c| * A.backward.un n p ≤ D * (Q.d-Q.c) := by
  obtain ⟨K,hK,h⟩ := stable_widths P
  obtain ⟨B,hB,hb⟩ := stable_cancel A 2
  refine ⟨K*B,mul_pos hK hB,?_⟩
  intro l n Q η hm x hx V g p hp
  obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hp
  obtain ⟨τ,hτ,he⟩ := hm.arc_shift hx hy
  have hw := (h l n Q x hx y hy).1
  let u := disk Q.U.b (x,y)
  let v := A.act τ (A.act n u)
  have hc : A.backward.un n v * A.st n u ≤ B := hb n u τ hτ
  rw [he]
  calc
    _ ≤ K*(A.st n u*(Q.d-Q.c)) * A.backward.un n v :=
      mul_le_mul_of_nonneg_right hw (A.backward.factor_pos A.backward.unstable_line _ _).le
    _ = K*(A.backward.un n v * A.st n u)*(Q.d-Q.c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hK.le)
      (sub_nonneg.mpr Q.ver.le)

end Flows.Anosov.Scales
