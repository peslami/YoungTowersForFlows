import Flows.Billiards3D.Visits.VisitRewind

/-! # VisitChain -/

open Billiard3D Real Set
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
variable {T : Table} {w u : Orbit T} {m : ℕ} {δ s D : ℝ}

/-- The product of the inverse incidence cosines after
the central collision and the resulting distance multiplier. -/
def angles (w : Orbit T) (n : ℕ) :=
  ∏ j ∈ Finset.range n, (w.cosine (↑j+1))⁻¹

/-- Multiplier. -/
def multiplier (w : Orbit T) (D : ℝ) (n : ℕ) := (16*D^2)^n * w.angles n

/-- Multiplier succ. -/
theorem multiplier_succ (w : Orbit T) (D : ℝ) (n : ℕ) :
    w.multiplier D (n+1) = 16*D^2*(w.cosine (↑n+1))⁻¹*w.multiplier D n := by
  rw [multiplier,angles,pow_succ,Finset.prod_range_succ,multiplier,angles]
  ring

/-- Multiplier pos. -/
theorem multiplier_pos (w : Orbit T) (h : 1 ≤ D) (n : ℕ) : 0 < w.multiplier D n := by
  have hp := zero_lt_one.trans_le h
  exact mul_pos (by positivity) (Finset.prod_pos fun j _ => inv_pos.mpr (w.cosine_pos _))

/-- Multiplier mono. -/
theorem multiplier_mono (w : Orbit T) (h : 1 ≤ D) : Monotone (w.multiplier D) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [multiplier_succ]
  apply le_mul_of_one_le_left (w.multiplier_pos h n).le
  exact one_le_mul_of_one_le_of_one_le (by nlinarith)
    ((one_le_inv₀ (w.cosine_pos _)).mpr (w.cosine_le_one _))

/-- Every prefix has a smaller multiplier than the full
word. The terminal bound therefore supplies the smallness needed
before each flight. -/
theorem Uniform.chain (H : Uniform T δ D) (hb : w.ball 0 = u.ball 0)
    (hs : 0 < s) (hf : ∀ k : ℕ, k < m → w.Far k s ∧ s ≤ w.cosine (↑k+1))
    (h : 8*D^2*(w.multiplier D m * separation w u 0) < s^2) :
    ∀ k : ℕ, k ≤ m → w.ball k = u.ball k ∧
      separation w u k ≤ w.multiplier D k * separation w u 0 := by
  intro k hk
  induction k with
  | zero => simp [hb,multiplier,angles]
  | succ k ih =>
    have hkm : k < m := hk
    obtain ⟨ha,hb'⟩ := ih hkm.le
    have hc := hb'.trans (mul_le_mul_of_nonneg_right
      (w.multiplier_mono H.one hkm.le) (show 0 ≤ separation w u 0 by unfold separation; positivity))
    obtain ⟨hd,he⟩ := H.step ha (hf k hkm).1 (hf k hkm).2 hs
      ((mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 8*D^2)).trans_lt h)
    rw [Nat.cast_succ,multiplier_succ,mul_assoc (16*D^2*_) _ _]
    exact ⟨hd,he.trans (mul_le_mul_of_nonneg_left hb'
      (mul_nonneg (by positivity) (inv_pos.mpr (w.cosine_pos _)).le))⟩

end Flows.Billiards3D.Section.Orbit
