module

public import Flows.Anosov.Passages.TransverseQuarter

/-! # Iteration over nested scales -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Transverse
variable {I D Q : Set ℝ} {ν : Measure ℝ} {c : ℝ}

/-- Iteration of the mass bounds.
Insert a containing half interval at every step of the induction. -/
theorem Quarter.scales [IsFiniteMeasure ν] (h : Quarter ν I c)
    (hc : 0 < c) (hc' : c ≤ 1/2) (hI : IsCompact I) (hD : OrdConnected D)
    (hn : D.Nonempty) (n : ℕ) (hQ : OrdConnected Q) (hd : D ⊆ Q)
    (hq : Q ⊆ I) (hw : 0 < volume.real Q)
    (hl : (1/2:ℝ)^(n+1) < volume.real D / volume.real Q)
    (hu : volume.real D / volume.real Q ≤ (1/2:ℝ)^n) :
    c^(n+1) * ν.real Q ≤ ν.real D ∧ ν.real D ≤ (1-c)^n * ν.real Q := by
  induction n generalizing Q with
  | zero =>
    simp only [zero_add,pow_one,pow_zero,one_mul] at hl ⊢
    exact ⟨h _ _ hD hQ hd hq hw (by linarith [(lt_div_iff₀ hw).mp hl]),measureReal_mono hd⟩
  | succ n ih =>
    have hs : volume.real D ≤ volume.real Q / 2 := by
      have ht : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [pow_succ] at hu
      linarith [(div_le_iff₀ hw).mp hu,mul_le_mul_of_nonneg_right ht hw.le]
    obtain ⟨R,hR,h₁,h₂,hr⟩ := half hD hQ hd hn (hI.bddBelow.mono hq)
      (hI.bddAbove.mono hq) hs
    have hr' : 0 < volume.real R := hr.symm ▸ half_pos hw
    have he : volume.real D / volume.real R = 2 * (volume.real D / volume.real Q) := by
      rw [hr]; ring
    have hm := h R Q hR hQ h₂ hq hw (by linarith)
    have hm' := h.upper hI hR hQ h₂ hq (hn.mono h₁) hw hr.le
    obtain ⟨ha,hb⟩ := ih hR h₁ (h₂.trans hq) hr'
      (by rw [pow_succ] at hl; linarith) (by rw [pow_succ] at hu; linarith)
    constructor
    · rw [pow_succ c (n+1),mul_assoc]
      exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans ha
    rw [pow_succ (1-c),mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left hm' (pow_nonneg (by linarith) _))

end Flows.Anosov.Transverse
