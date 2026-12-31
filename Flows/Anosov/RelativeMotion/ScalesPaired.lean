module

public import Flows.Anosov.RelativeMotion.ScalesMargins
public import Flows.Anosov.RelativeMotion.ScalesExchange

/-! # Reading a band in both directions -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n : ℕ} {l l' x y z u : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

/-- Image endpoints.
Recover both possible orders of the two endpoints. -/
theorem Band.image_ends (Q : Band P n l) {a b : ℝ} (hab : a < b)
    (h : coord Q.S.g n '' Icc Q.c Q.d = Icc a b) :
    (coord Q.S.g n Q.c = a ∧ coord Q.S.g n Q.d = b) ∨
    (coord Q.S.g n Q.c = b ∧ coord Q.S.g n Q.d = a) := by
  have hc := left_mem_Icc.mpr Q.ver.le
  have hw := Q.weight hc
  have hd : ContinuousOn (coord Q.S.g n) (Icc Q.c Q.d) :=
    fun _ hx => (Q.regular.derivative le_rfl hx).1.continuousAt.continuousWithinAt
  rcases (Q.regular.derivative le_rfl hc).2.1.lt_or_gt with h₁|h₁
  · have ha : AntitoneOn (coord Q.S.g n) (Icc Q.c Q.d) := by
      intro x hx z hz hle
      rw [← sub_nonpos,displacement Q.regular hc hw hx hz]
      have he := (hw.increasing hx hz hle).1
      exact mul_nonpos_of_nonpos_of_nonneg h₁.le
        ((mul_nonneg (sub_nonneg.mpr hle) (exp_pos _).le).trans he)
    have he := (Icc_eq_Icc_iff hab.le).mp
      (h.symm.trans (hd.image_Icc_of_antitoneOn Q.ver.le ha))
    exact Or.inr ⟨he.2.symm,he.1.symm⟩
  have ha : MonotoneOn (coord Q.S.g n) (Icc Q.c Q.d) := by
    intro x hx z hz hle
    rw [← sub_nonneg,displacement Q.regular hc hw hx hz]
    exact mul_nonneg h₁.le ((mul_nonneg (sub_nonneg.mpr hle) (exp_pos _).le).trans
      (hw.increasing hx hz hle).1)
  have he := (Icc_eq_Icc_iff hab.le).mp (h.symm.trans (hd.image_Icc_of_monotoneOn Q.ver.le ha))
  exact Or.inl ⟨he.1.symm,he.2.symm⟩

/-- Paired bands.
Match the terminal and initial coordinate intervals under reversal. -/
structure Paired (Q : Band P n l) (R : Band P' n l') : Prop where
  chart : ∀ w, disk R.U.b w = disk (Q.S.W n).b w.swap
  horizontal : coord R.S.g n '' Icc R.c R.d = Icc Q.a Q.b
  vertical : coord Q.S.g n '' Icc Q.c Q.d = Icc R.a R.b
  first : LeftInvOn (coord Q.S.f n) (coord R.S.g n) (Icc R.c R.d)
  second : LeftInvOn (coord R.S.f n) (coord Q.S.g n) (Icc Q.c Q.d)

section
open Paired
variable (h : Paired Q R)
include h

/-- Initial labels.
Read the stable image of the reversed passage. -/
theorem Paired.initial (hx : x ∈ Icc R.c R.d) : coord R.S.g n x ∈ Icc Q.a Q.b :=
  h.horizontal ▸ mem_image_of_mem _ hx

/-- Terminal labels.
Read the stable image of the forward passage. -/
theorem Paired.terminal (hy : y ∈ Icc Q.c Q.d) : coord Q.S.g n y ∈ Icc R.a R.b :=
  h.vertical ▸ mem_image_of_mem _ hy

/-- Forward image.
Apply the inverse identity on the opposite interval. -/
theorem Paired.forward (hx : x ∈ Icc Q.a Q.b) : coord Q.S.f n x ∈ Icc R.c R.d := by
  rw [← h.horizontal] at hx
  obtain ⟨v,hv,rfl⟩ := hx
  rwa [h.first.eq hv]

/-- Widths.
Express both image widths without orientation. -/
theorem Paired.widths :
    |coord R.S.g n R.d - coord R.S.g n R.c| = Q.b-Q.a ∧
    |coord Q.S.g n Q.d - coord Q.S.g n Q.c| = R.b-R.a := by
  constructor
  · rcases R.image_ends Q.hor h.horizontal with ⟨he,hf⟩|⟨he,hf⟩
    · rw [he,hf,abs_of_pos (sub_pos.mpr Q.hor)]
    rw [he,hf,abs_sub_comm,abs_of_pos (sub_pos.mpr Q.hor)]
  rcases Q.image_ends R.hor h.vertical with ⟨he,hf⟩|⟨he,hf⟩
  · rw [he,hf,abs_of_pos (sub_pos.mpr R.hor)]
  rw [he,hf,abs_sub_comm,abs_of_pos (sub_pos.mpr R.hor)]

/-- Reversed reading.
Compute the same circuit with exchanged coordinates. -/
theorem Paired.read (hx : x ∈ Icc R.c R.d) (hz : z ∈ Icc R.c R.d)
    (hy : y ∈ Icc Q.c Q.d) (hu : u ∈ Icc Q.c Q.d) :
    (A.backward.coefficients R.U.b).time (coord Q.S.g n y) (coord Q.S.g n u) x z =
      (A.coefficients Q.U.b).time (coord R.S.g n x) (coord R.S.g n z) y u := by
  have he := Q.swap_transport h.chart (h.initial hx) (h.initial hz) hy hu
  rwa [h.first.eq hx,h.first.eq hz] at he

end

/-- Circuit.
Choose the reference coordinates at opposite ends. -/
def circuit (Q : Band P n l) (R : Band P' n l') (x z : ℝ) :=
  (A.coefficients Q.U.b).time (coord R.S.g n x) (coord R.S.g n z)

/-- Orientation.
Record the order of the inverse image endpoints. -/
def orientation (Q : Band P n l) (R : Band P' n l') : ℝ :=
  if coord R.S.g n R.c = Q.a then 1 else -1

/-- Signed comparison.
Retain the sign of the oriented circuit. -/
theorem Paired.signed (h : Paired Q R) :
    circuit Q R R.c R.d Q.c Q.d =
      orientation Q R * (A.coefficients Q.U.b).time Q.a Q.b Q.c Q.d := by
  unfold circuit orientation
  rcases R.image_ends Q.hor h.horizontal with ⟨he,hf⟩|⟨he,hf⟩
  · rw [he,hf,ite_eq_left rfl,one_mul]
  rw [he,hf,ite_eq_right Q.hor.ne',neg_one_mul,Circulation.Form.reverse_x]

/-- Absolute comparison.
Remove the orientation sign. -/
theorem Paired.absolute (h : Paired Q R) :
    |circuit Q R R.c R.d Q.c Q.d| = |(A.coefficients Q.U.b).time Q.a Q.b Q.c Q.d| := by
  rw [h.signed,abs_mul]
  simp [orientation, apply_ite abs]

end Flows.Anosov.Scales
