module

public import Flows.Anosov.Scales.ScalesWitnessCircuit
public import Flows.Anosov.Scales.ScalesCarriedGrowth
public import Flows.Anosov.Scales.ScalesLarge

/-! # Detecting a large circuit in the target disk -/

@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {m n : ℕ} {l l' H K i j a b x y : ℝ} {J : Set ℝ}
    {D : Band P m l} {Q : Band P n l'}
variable {V : Volume M} {C c δ z t p q r : ℝ} {R : TestArc P} {h : Reference A V}

/-- Carried detection.
Transfer the bound using circuit preservation and width comparison. -/
theorem Carried.detects (hw : Carried D Q H K i j J a b)
    (hij : i < j) (hC : 0 < C) (hc : 0 < c) (hW : j-i ≤ C * (b-a))
    (hz : z ∈ Icc D.c D.d) (ht : t ∈ Icc D.c D.d)
    (hf : c * (b-a) ≤ |(A.coefficients D.U.b).time a b z t|) :
    Q.detects (c/C) i j J := by
  obtain ⟨u,hu,v,hv,he⟩ := hw.value z hz t ht
  refine ⟨u,hu,v,hv,?_⟩
  rw [← he,abs_of_pos (sub_pos.mpr hij)]
  refine le_trans ?_ hf
  calc
    _ ≤ c/C * (C * (b-a)) := mul_le_mul_of_nonneg_left hW (div_pos hc hC).le
    _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ hC.ne']

/-- Detection after the composed passage.
Choose uniform constants before fixing the two bands. -/
theorem carried_detects (hk : 0 < K) (H T B : ℝ) (hC : 0 < C) (hr : 0 < r)
    (hc : 0 < c) (hz : z ∈ R.J) (ht : t ∈ R.J) (hp : p ∈ R.J) (hq : q ∈ R.J)
    (hf : WitnessCircuit R h δ x z t p q c) :
    ∃ d > 0, ∀ F : ℝ, ∃ α > 0,
      ∀ m n (D : Band P m l) (Q : Band P n l'), (m : ℝ) ≤ F →
      D.U = R.U → D.c = R.a → D.d = R.b → Icc D.a D.b ⊆ ball x d →
      D.forward h C δ T → Q.forward h B δ T →
      ∀ i j J a b, Carried D Q H K i j J a b → i < j → Icc i j ⊆ Icc Q.a Q.b →
      r ≤ |coord Q.S.f n j - coord Q.S.f n i| → Q.detects α i j J := by
  obtain ⟨L,hL,he⟩ := carried_expansion (l := l) (l' := l') P hk H
  obtain ⟨G,hG,hg⟩ := carried_growth (l := l) (l' := l') P h T H hC B
  obtain ⟨d,hd,hw⟩ := hf (r/L) (div_pos hr hL) G hG.le 0
  refine ⟨d,hd,?_⟩
  intro F
  obtain ⟨E,hE,hu⟩ := carried_window (l := l) (l' := l') P hk F
  refine ⟨c/E,div_pos hc hE,?_⟩
  intro m n D Q hm hU ha hb hi hD hQ i j J a b hcar hij hI hsize
  have hJ : R.J ⊆ Icc D.c D.d := by rw [ha,hb]; exact R.inside.trans Ioo_subset_Icc_self
  have hy := hJ R.label
  have hex := (div_le_iff₀' hL).mpr (hsize.trans (he m n D Q i j J a b hcar hij hI R.y hy))
  have hj := hg m n D Q K i j J a b hcar δ hD hQ R.y hy
  have hw' := hu m n D Q hm H i j J a b hcar
  rw [hU] at hex hj
  have hv := hw a b hcar.order (hcar.inside.trans hi) a (left_mem_Icc.mpr hcar.order.le)
    (m+n) hex 0 (by simp) (by rw [A.zero]; exact hj)
  rw [← hU] at hv
  exact hv.elim (hcar.detects hij hE hc hw' (hJ hz) (hJ ht))
    (hcar.detects hij hE hc hw' (hJ hp) (hJ hq))

end Flows.Anosov.Scales
