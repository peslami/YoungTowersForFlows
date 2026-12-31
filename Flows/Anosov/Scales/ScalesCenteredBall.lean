module

public import Flows.Anosov.Scales.ScalesIntrinsicWidths
public import Flows.Anosov.Passages.TransversePassageTransfer

/-! # Coverage of a neighborhood in the terminal interval -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {x l a b d : ℝ}

/-- Unstable width.
Use distortion on each initial subinterval. -/
theorem horizontal_width (P : Parameters A) :
    ∃ K > 0, ∀ n (Q : Band P n l), ∀ x ∈ Icc Q.a Q.b, ∀ y ∈ Icc Q.c Q.d,
      ∀ a b : ℝ, a < b → Icc a b ⊆ Icc Q.a Q.b →
        Comparable K |coord Q.S.f n b - coord Q.S.f n a| (A.un n (disk Q.U.b (x,y)) * (b-a)) := by
  obtain ⟨K,hK,h⟩ := derivatives (l := l) P
  refine ⟨exp P.osc*K,by positivity,?_⟩
  intro n Q x hx y hy a b hab hi
  obtain ⟨hu,hu',_⟩ := h n Q x hx y hy
  obtain ⟨hf,hg⟩ := P.regular Q.track
  have ht := P.widths Q.U n Q.R Q.S Q.track
  have hd := (Passage.distortion hf hg P.rate P.length
    (fun _ hk => (ht _ hk.le).1) (fun _ hk => (ht _ hk.le).2) le_rfl).1
  exact Comparable.length ⟨hu,hu'⟩ hK.le (sub_nonneg.mpr hab.le) (D := P.osc)
    (width hf hab (hi.trans Q.first.ge) (Q.first.ge hx) hd)

/-- Ball in the image.
Use the distances to both endpoint images. -/
theorem interior_ball {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hx : x ∈ Icc a b) (ha : d ≤ |f x - f a|) (hb : d ≤ |f b - f x|) :
    ball (f x) d ⊆ f '' Icc a b := by
  have hab := hx.1.trans hx.2
  have h₁ := left_mem_Icc.mpr hab
  have h₂ := right_mem_Icc.mpr hab
  intro z hz
  rw [mem_ball,Real.dist_eq,abs_lt] at hz
  rcases hc.strictMonoOn_of_injOn_Icc' hab hi with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.monotoneOn h₁ hx hx.1))] at ha
    rw [abs_of_nonneg (sub_nonneg.mpr (h.monotoneOn hx h₂ hx.2))] at hb
    exact intermediate_value_Icc hab hc ⟨by linarith,by linarith⟩
  rw [abs_of_nonpos (sub_nonpos.mpr (h.antitoneOn h₁ hx hx.1))] at ha
  rw [abs_of_nonpos (sub_nonpos.mpr (h.antitoneOn hx h₂ hx.2))] at hb
  exact intermediate_value_Icc' hab hc ⟨by linarith,by linarith⟩

/-- Uniform coverage.
Apply the width estimate on the two sides of the center. -/
theorem centered_ball (P : Parameters A) (hl : 0 < l) :
    ∃ d > 0, ∀ n (Q : Band P n l), ∀ x, Q.a + Q.b = 2*x →
      ball (coord Q.S.f n x) d ⊆ coord Q.S.f n '' Icc Q.a Q.b := by
  obtain ⟨K,hK,h⟩ := horizontal_width (l := l) P
  refine ⟨l/(2*K*K),by positivity,?_⟩
  intro n Q x hx
  have ha : Q.a < x := by linarith [Q.hor]
  have hb : x < Q.b := by linarith [Q.hor]
  have hi : x ∈ Icc Q.a Q.b := ⟨ha.le,hb.le⟩
  have ho : OrdConnected Q.R.I := Q.first.symm ▸ ordConnected_Icc
  obtain ⟨hc,hj⟩ := Transverse.one_to_one (P.regular Q.track).1 ho le_rfl
  rw [Q.first] at hc hj
  have h₀ := h n Q x hi Q.c (left_mem_Icc.mpr Q.ver.le)
  have ht := Q.reached.trans (h₀ Q.a Q.b Q.hor Subset.rfl).1
  refine interior_ball hc hj hi ?_ ?_
  · rw [div_le_iff₀ (by positivity : 0 < 2*K*K),mul_comm, mul_assoc]
    refine ht.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h₀ Q.a x ha (Icc_subset_Icc_right hb.le)).2 (by positivity : 0 ≤ 2*K))
    rw [show Q.b-Q.a = 2*(x-Q.a) by linarith]
    exact le_of_eq (by ring)
  rw [div_le_iff₀ (by positivity : 0 < 2*K*K),mul_comm,mul_assoc]
  refine ht.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h₀ x Q.b hb (Icc_subset_Icc_left ha.le)).2 (by positivity : 0 ≤ 2*K))
  rw [show Q.b-Q.a = 2*(Q.b-x) by linarith]
  exact le_of_eq (by ring)

end Flows.Anosov.Scales
