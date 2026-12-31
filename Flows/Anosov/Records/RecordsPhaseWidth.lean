module

public import Flows.Anosov.Records.RecordsInitialSlice

/-! # Changing the common phase -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {I Q : ArcCell} {t D : ℝ}

/-- Expansion on a bounded time interval.
Use a positive minimum over the allowed phases. -/
theorem phase_lower (A : Flow M) (T : ℝ) :
    ∃ D > 0, ∀ t : ℝ, |t| ≤ T → ∀ p, D ≤ A.un t p := by
  obtain ⟨B,c,hB,hc,h⟩ := A.forward_rate
  obtain ⟨a,_,ha⟩ := A.factor_lower A.unstable_line (fun s x v => (A.invariant s x v).2.mp) (-T)
  refine ⟨B * exp (-a),by positivity,?_⟩
  intro t ht p
  have hu : 0 ≤ t+T := by linarith [(abs_le.mp ht).1]
  have hv := (le_mul_of_one_le_right hB.le (Real.one_le_exp_iff.mpr (mul_nonneg hc.le hu))).trans
    (h _ hu (A.act (-T) p))
  have hw : exp (-a) ≤ A.un (-T) p := by simpa [un] using ha 1 p
  have he := mul_le_mul hv hw (exp_pos _).le (A.factor_pos A.unstable_line _ _).le
  unfold un at he ⊢
  rwa [← A.factor_add A.unstable_line (fun s x v => (A.invariant s x v).2.mp),
    show t + T + -T = t by ring] at he

/-- Shifted width.
Apply the unstable expansion to the transported arc. -/
theorem phase_width (h : A.UnstableSegment γ I.left I.right)
    (hq : Q.closed ⊆ I.closed) (hd : ∀ p, D ≤ A.un t p) (n : ℕ) :
    D * Q.width (travelled A γ I.left n) ≤
      Q.width (travelled A (A.act t ∘ γ) I.left n) := by
  have ha := hq (left_mem_Icc.mpr Q.lt.le)
  have hb := hq (right_mem_Icc.mpr Q.lt.le)
  obtain ⟨z,_,he⟩ := (h.transport n).coord_ratio t ha hb Q.lt
  have hg : A.act t ∘ (A.act n ∘ γ) = A.act n ∘ (A.act t ∘ γ) := by
    funext x
    simp only [Function.comp_apply,A.add,add_comm t]
  rw [hg] at he
  exact (mul_le_mul_of_nonneg_right (hd _) (sub_nonneg.mpr
    ((h.transport n).coord_strict ha hb Q.lt).le)).trans_eq he.symm

/-- Removing the shift.
Apply the same argument in the opposite direction. -/
theorem unphase_width (h : A.UnstableSegment γ I.left I.right)
    (hq : Q.closed ⊆ I.closed) (hd : ∀ p, D ≤ A.un (-t) p) (n : ℕ) :
    D * Q.width (travelled A (A.act t ∘ γ) I.left n) ≤
      Q.width (travelled A γ I.left n) := by
  have h' := phase_width (I := I) (h.transport t) hq hd n
  rwa [show A.act (-t) ∘ (A.act t ∘ γ) = γ by
    funext z; simp only [Function.comp_apply,A.add,neg_add_cancel,A.zero]] at h'

/-- Arc after phase correction.
Use the cell width to bound the corrected length. -/
theorem phase_cell_arc {K n : ℕ} {x y r l : ℝ}
    (h : A.UnstableSegment γ I.left I.right)
    (F : ArcPartitions I (fun i => travelled A (A.act t ∘ γ) I.left (K*i)) l)
    (hq : Q ∈ (F.atBlock n).cells) (hD : 0 < D) (hd : ∀ p, D ≤ A.un t p)
    (hl : 2*l ≤ D*r) (hx : x ∈ Q.closed) (hy : y ∈ Q.closed) :
    ∃ σ, Tangent A.unstable σ ∧ σ 0 = A.act (K*n:ℕ) (γ x) ∧
      σ 1 = A.act (K*n:ℕ) (γ y) ∧ length A σ ≤ ENNReal.ofReal r := by
  have hs := ArcCell.closed_subset ((F.atBlock n).sub _ hq)
  have ht := h.transport (↑(K*n:ℕ))
  obtain ⟨σ,hσ,h₀,h₁,he⟩ := unit_arc ht (hs hx) (hs hy)
  refine ⟨σ,hσ,h₀,h₁,he.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
  have hw := le_of_mul_le_mul_left
    ((phase_width h hs hd (K*n)).trans ((F.sized n _ hq).2.trans hl)) hD
  have hm (z) (hz : z ∈ Q.closed) :
      travelled A γ I.left (K*n) Q.left ≤ travelled A γ I.left (K*n) z ∧
      travelled A γ I.left (K*n) z ≤ travelled A γ I.left (K*n) Q.right :=
    ⟨ht.coord_strict.monotoneOn (hs (left_mem_Icc.mpr Q.lt.le)) (hs hz) hz.1,
      ht.coord_strict.monotoneOn (hs hz) (hs (right_mem_Icc.mpr Q.lt.le)) hz.2⟩
  exact le_trans (abs_sub_le_iff.mpr ⟨sub_le_sub (hm y hy).2 (hm x hx).1,
    sub_le_sub (hm x hx).2 (hm y hy).1⟩) hw

end Flows.Anosov.Records
