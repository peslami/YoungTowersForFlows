module

public import Flows.Anosov.Scales.ScalesLateVisits
public import Flows.Anosov.Scales.ScalesCarried
public import Flows.Anosov.RelativeMotion.RelativeTrackedJac

/-! # Growth along a composed passage -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {m n : ℕ} {l l' H K i j a b x y : ℝ} {J : Set ℝ}
    {D : Band P m l} {Q : Band P n l'}
variable {V : Volume M} {B C δ : ℝ}

/-- Forward growth.
Specify one initial point and bounded time shift for the Jacobian estimate. -/
def Band.forward (Q : Band P n l) (h : Reference A V) (B δ H : ℝ) :=
  ∃ u ∈ Icc Q.a Q.b, ∃ v ∈ Icc Q.c Q.d, ∃ s : ℝ, |s| ≤ H ∧
    ∀ i : ℕ, i ≤ n → h.jac i (A.act s (disk Q.U.b (u,v))) ≤ B * exp (2*δ*i)

/-- Growth throughout the band.
Apply distortion to vary the initial point. -/
theorem forward_all (P : Parameters A) (h : Reference A V) (T H : ℝ) :
    ∃ L > 0, ∀ n (Q : Band P n l), ∀ B δ : ℝ, Q.forward h B δ T →
      ∀ x ∈ Icc Q.a Q.b, ∀ y ∈ Icc Q.c Q.d, ∀ τ : ℝ, |τ| ≤ H →
        ∀ i : ℕ, i ≤ n →
          h.jac i (A.act τ (disk Q.U.b (x,y))) ≤ L * B * exp (2*δ*i) := by
  obtain ⟨L,hL,hg⟩ := P.tracked_jac h (max T H)
  refine ⟨L,hL,?_⟩
  rintro n Q B δ ⟨u,hu,v,hv,s,hs,hw⟩ x hx y hy τ hτ i hi
  rw [mul_assoc]
  exact (hg Q.U n Q.R Q.S Q.track x (Q.first.ge hx) u (Q.first.ge hu)
    y (Q.second hy) v (Q.second hv) τ (hτ.trans (le_max_right _ _))
    s (hs.trans (le_max_left _ _)) i hi).trans (mul_le_mul_of_nonneg_left (hw i hi) hL.le)

/-- Appending an orbit segment.
Join the exponential estimates at the common time. -/
theorem append_growth (h : Reference A V) {p : M}
    (hd : ∀ i : ℕ, i ≤ m → h.jac i p ≤ C * exp (2*δ*i))
    (hq : ∀ i : ℕ, i ≤ n → h.jac i (A.act m p) ≤ B * exp (2*δ*i)) :
    ∀ i : ℕ, i ≤ m+n → h.jac i p ≤ max C (B*C) * exp (2*δ*i) := by
  intro i hi
  by_cases hm : i ≤ m
  · exact (hd i hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  let j := i-m
  have he : i = j+m := (Nat.sub_add_cancel (Nat.le_of_lt (lt_of_not_ge hm))).symm
  have hj : j ≤ n := by omega
  rw [he,Nat.cast_add,h.jac_add]
  calc
    _ ≤ (B * exp (2*δ*j)) * (C * exp (2*δ*m)) :=
      mul_le_mul (hq j hj) (hd m le_rfl) (h.jac_pos _ _).le
        ((h.jac_pos _ _).le.trans (hq _ hj))
    _ = (B*C) * exp (2*δ*(j+(m:ℝ))) := by rw [mul_add,exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

/-- Growth through a carried interval.
Keep the constant independent of the visit time. -/
theorem carried_growth (P : Parameters A) (h : Reference A V)
    (T H : ℝ) (hC : 0 < C) (B : ℝ) :
    ∃ G > 0, ∀ m n (D : Band P m l) (Q : Band P n l'),
      ∀ K i j J a b, Carried D Q H K i j J a b → ∀ δ : ℝ,
      D.forward h C δ T → Q.forward h B δ T →
      ∀ y ∈ Icc D.c D.d, ∀ k : ℕ, k ≤ m+n →
        h.jac k (disk D.U.b (a,y)) ≤ G * exp (2*δ*k) := by
  obtain ⟨L,hL,h₁⟩ := forward_all (l := l) P h T 0
  obtain ⟨M',hM,h₂⟩ := forward_all (l := l') P h T H
  refine ⟨max (L*C) (M'*B*(L*C)),lt_max_of_lt_left (mul_pos hL hC),?_⟩
  intro m n D Q K i j J a b hc δ hd hq y hy
  obtain ⟨u,hu,v,hv,τ,hτ,he⟩ := hc.anchor y hy
  have ha := h₁ m D C δ hd a (hc.inside (left_mem_Icc.mpr hc.order.le))
    y hy 0 (by simp)
  rw [A.zero] at ha
  have hb := h₂ n Q B δ hq u hu v hv (-τ) (by rwa [abs_neg])
  rw [he,A.add,neg_add_cancel,A.zero] at hb
  exact append_growth h ha hb

end Flows.Anosov.Scales
