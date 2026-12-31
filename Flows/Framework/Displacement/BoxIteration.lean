module

public import Flows.Framework.Displacement.OneBoxConditions

/-! # Coherence under changes of past -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
namespace Boxes
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {ν : Measure X} {m : Measure Y}
    {Z : Set X} {W : Set (X → ℝ≥0∞)} {C c γ b β α r ρ : ℝ}
variable {D : Data X Y} {x z : X} {P : Set X × Set Y}

omit [MeasurableSpace X] in
/-- Exchange within a box. For almost every
new past with image in the box, a bound valid on almost all of
the old past factor propagates through the strip. -/
theorem Pair.exchange (h : Pair B m D C b β r x z)
    (hp : P ∈ D.boxes) (hx : x ∈ P.1) (hz : z ∈ P.1)
    (hm : MeasurableSet P.2) (hv : 0 < m P.2) {R : ℝ≥0∞}
    (hg : ∀ᵐ v ∂m.restrict P.2, D.gauge x z v ≤ R) (i : ι) :
    ∀ᵐ y ∂m, B.stable i y ∈ P.2 →
      D.gauge (B.inverse i x) (B.inverse i z) y ≤
        ENNReal.ofReal b * R + ENNReal.ofReal (C * r ^ (1 + 2*β)) := by
  have hne : m.restrict P.2 ≠ 0 := by
    intro he
    apply hv.ne'
    simpa using congrArg (fun μ : Measure Y => μ univ) he
  let _ : (ae (m.restrict P.2)).NeBot := ae_neBot.mpr hne
  filter_upwards [h.change i P hp hx hz] with y hy
  intro he
  obtain ⟨v,hv',hg'⟩ := (((ae_restrict_iff' hm).mpr (hy he)).and hg).exists
  exact hv'.trans (add_le_add_left (mul_le_mul_right hg' _) _)

/-- Iterated bound. The sequence of gauge values
may use a different past at each step. A negative factor in the
real formulation is replaced by zero for nonnegative gauges. -/
theorem iterate {u : ℕ → ℝ≥0∞} {R E : ℝ} (hb : b < 1) (he : 0 ≤ E) (hr : 0 ≤ R)
    (h₀ : u 0 ≤ ENNReal.ofReal R) {n : ℕ}
    (hs : ∀ j < n, u (j+1) ≤ ENNReal.ofReal b * u j + ENNReal.ofReal E) :
    u n ≤ ENNReal.ofReal ((max b 0) ^ n * R + E / (1 - max b 0)) := by
  have h0 : 0 ≤ max b 0 := le_max_right _ _
  have h1 : 0 < 1 - max b 0 := sub_pos.mpr (max_lt hb zero_lt_one)
  have hd := div_nonneg he h1.le
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    exact h₀.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hd))
  | succ n ih =>
    have h := ih (fun j hj => hs j (by omega))
    refine (hs n (by omega)).trans ((add_le_add_left (mul_le_mul
      (ENNReal.ofReal_le_ofReal (le_max_left b 0)) h (by positivity) (by positivity)) _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul h0,← ENNReal.ofReal_add
      (mul_nonneg h0 (add_nonneg (mul_nonneg (pow_nonneg h0 _) hr) hd)) he]
    congr 1
    rw [pow_succ]
    field_simp
    ring

/-- For Remark 3.3. Error relative to the inner scale. The
lower edge of the band gives the same gain for all inner scales. -/
theorem band_error (hr : 0 < r) (hρ : r ^ (1 + β) ≤ ρ) (hC : 0 ≤ C) (hb : b < 1) :
    C * r ^ (1 + 2*β) / (1 - max b 0) ≤ C / (1 - max b 0) * ρ * r ^ β := by
  have hp := sub_pos.mpr (max_lt hb zero_lt_one)
  rw [show 1 + 2*β = (1 + β) + β by ring,Real.rpow_add hr]
  calc
    _ = C / (1 - max b 0) * r ^ (1+β) * r ^ β := by ring
    _ ≤ _ := by gcongr

end Boxes
end Flows.Framework
