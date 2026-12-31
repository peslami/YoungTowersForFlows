module

public import Flows.Anosov.Records.RecordsTravelled
public import Flows.Anosov.Sections.SectionArcDistance

/-! # Contraction from a terminal arc -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {I Q : ArcCell} {γ : ℝ → M} {l t C : ℝ}

/-- Backward contraction.
Use the arc coordinate of the transported segment. -/
theorem backward (h : A.UnstableSegment γ I.left I.right) (hq : Q.closed ⊆ I.closed)
    (hw : Q.width (A.arcCoord γ I.left) ≤ 2*l)
    (hC : 0 < C) (he : ∀ p, A.un (-t) p ≤ C) :
    ∀ x ∈ Q.closed, ∀ y ∈ Q.closed, dist (A.act (-t) (γ x)) (A.act (-t) (γ y)) ≤ C*(2*l) := by
  let g := A.act (-t) ∘ γ
  let F := A.arcCoord g I.left
  have hu := h.transport (-t)
  have hx := hq (left_mem_Icc.mpr Q.lt.le)
  have hy := hq (right_mem_Icc.mpr Q.lt.le)
  obtain ⟨z,_,hz⟩ := h.coord_ratio (-t) hx hy Q.lt
  have hb : F Q.right - F Q.left ≤ C*(2*l) := by
    refine hz.trans_le ?_
    exact mul_le_mul (he _) hw (sub_nonneg.mpr (h.coord_strict hx hy Q.lt).le) hC.le
  have hd (x) (h₁ : x ∈ Q.closed) (y) (h₂ : y ∈ Q.closed) (hxy : x ≤ y) :
      dist (g x) (g y) ≤ C*(2*l) :=
    (hu.dist_le (hq h₁) (hq h₂) hxy).trans ((sub_le_sub
      (hu.coord_strict.monotoneOn (hq h₂) hy h₂.2)
      (hu.coord_strict.monotoneOn hx (hq h₁) h₁.1)).trans hb)
  intro x h₁ y h₂
  rcases le_total x y with hxy|hyx
  · exact hd x h₁ y h₂ hxy
  rw [dist_comm]
  exact hd y h₂ x h₁ hyx

/-- Comparison before the terminal time.
Apply backward contraction to each transported cell. -/
theorem from_terminal (A : Flow M) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (I : ArcCell) (γ : ℝ → M), A.UnstableSegment γ I.left I.right →
      ∀ (l : ℝ) (K : ℕ) (P : ArcPartitions I (fun n => travelled A γ I.left (K*n)) l)
        (n : ℕ), ∀ Q ∈ (P.atBlock n).cells, ∀ x ∈ Q.closed, ∀ y ∈ Q.closed,
        ∀ T ≤ (↑(K*n:ℕ) : ℝ), ∀ t ∈ Icc 0 T,
          dist (A.act t (γ x)) (A.act t (γ y)) ≤ C*(2*l)*exp (-c*(T-t)) := by
  obtain ⟨C,c,hC,hc,hh⟩ := A.hyperbolic
  refine ⟨C,c,hC,hc,?_⟩
  intro I γ h l K P n Q hq x hx y hy T hT t ht
  let N : ℝ := ↑(K*n:ℕ)
  have hnt : 0 ≤ N-t := sub_nonneg.mpr (ht.2.trans hT)
  have hu (p) : A.un (-(N-t)) p ≤ C*exp (-c*(N-t)) :=
    A.factor_upper A.unstable_line _ _ _ (hh _ hnt p).2
  have hb := backward (h.transport N) (ArcCell.closed_subset ((P.atBlock n).sub Q hq))
    (P.sized n Q hq).2 (mul_pos hC (exp_pos _)) hu x hx y hy
  have hh' : -(N-t)+N = t := by ring
  simp only [Function.comp_apply,A.add,hh'] at hb
  apply hb.trans
  rw [mul_right_comm]
  have hl : 0 ≤ 2*l := by linarith [(P.sized n Q hq).1,(P.sized n Q hq).2]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_sub_right hT t) (neg_nonpos.mpr hc.le)))
    (mul_nonneg hC.le hl)

end Flows.Anosov.Records
