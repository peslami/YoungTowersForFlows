module

public import Flows.Framework.Criteria.Backward
public import Mathlib.Tactic.FieldSimp

/-! # Iterating coherence in the full box

A change of the past gives an estimate for the next pair of futures.
The exceptional pasts can vary with the step. At the last step we choose
one admissible past as a reference for both stable endpoints.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal

namespace Flows.Framework
variable {X Y ι : Type*} [MeasurableSpace Y]
  {B : BranchData X Y ι} {D : X → X → Y → ℝ≥0∞}
  {ν : Measure Y} {x x' : X} {b C E : ℝ}

/-- Coherence along a pair. For this pair of futures
and each finite continuation, we use (F6)(b) in the full box. The next
past and the reference past are integrated successively against the
stable marginal. The error \`E\` includes the scale and its constant. -/
def AlongPair (B : BranchData X Y ι) (D : X → X → Y → ℝ≥0∞)
    (ν : Measure Y) (b E : ℝ) (x x' : X) : Prop :=
  ∀ (w : List ι) (i : ι), ∀ᵐ y ∂ν, ∀ᵐ v ∂ν,
    D (B.inverse i (B.back w x)) (B.inverse i (B.back w x')) y ≤
      ENNReal.ofReal b * D (B.back w x) (B.back w x') v + ENNReal.ofReal E

/-- Iteration of the gauge. At each fixed depth the
conclusion holds for almost every reference past. -/
theorem AlongPair.iterate (h : AlongPair B D ν b E x x') (hν : ν ≠ 0)
    (hb : 0 ≤ b) (hb' : b < 1) (hE : 0 ≤ E) {R : ℝ} (hR : 0 ≤ R)
    (hD : ∀ᵐ y ∂ν, D x x' y ≤ ENNReal.ofReal R)
    (w : List ι) : ∀ᵐ y ∂ν, D (B.back w x) (B.back w x') y ≤
      ENNReal.ofReal (b ^ w.length * R + E / (1 - b)) := by
  let _ : (ae ν).NeBot := ae_neBot.mpr hν
  have h1 : 0 < 1 - b := sub_pos.mpr hb'
  have he : 0 ≤ E / (1 - b) := div_nonneg hE h1.le
  induction w using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul]
    exact hD.mono fun _ h₀ => h₀.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right he))
  | append_singleton w i ih =>
    rw [B.back_append, B.back_append, List.length_append, List.length_singleton]
    apply (h w i).mono
    intro y hy
    obtain ⟨v,hv,hd⟩ := (hy.and ih).exists
    refine hv.trans ((add_le_add_left (mul_le_mul_right hd (ENNReal.ofReal b)) _).trans_eq ?_)
    have hsum : 0 ≤ b ^ w.length * R + E / (1 - b) :=
      add_nonneg (mul_nonneg (pow_nonneg hb _) hR) he
    rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (mul_nonneg hb hsum) hE]
    congr 1
    rw [pow_succ]
    field_simp
    ring

omit [MeasurableSpace Y] in
/-- Gauge control at an anchor. Only the value at the
chosen past has to be finite. -/
theorem anchor_bound {s : X → Y → ℝ} (hC : 0 ≤ C) {M : ℝ} (hM : 0 ≤ M)
    {u : Y} (hg : ∀ v, magnitude s x x' u v ≤ ENNReal.ofReal C * D x x' u)
    (hu : D x x' u ≤ ENNReal.ofReal M) (y v : Y) :
    |displacement s x x' y v| ≤ 2 * C * M := by
  have hx (z : Y) : |displacement s x x' u z| ≤ C * M := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hM)).mp
    rw [ENNReal.ofReal_mul hC]
    exact (hg z).trans (mul_le_mul_right hu _)
  exact (displacement_anchor s x x' u y v).trans
    ((add_le_add (hx v) (hx y)).trans_eq (by ring))

/-- Prefix estimate with error. The initial size may
contain a large endpoint factor. The accumulated error does not. -/
theorem AlongPair.prefix_bound [MetricSpace X] [MetricSpace Y] {lam ζ K : ℝ}
    (h : AlongPair B D ν b E x x') (hν : ν ≠ 0)
    (hb : 0 ≤ b) (hb' : b < 1) (hE : 0 ≤ E) {R : ℝ} (hR : 0 ≤ R)
    (hD : ∀ᵐ u ∂ν, D x x' u ≤ ENNReal.ofReal R)
    (hs : StripEstimates B lam ζ K) (hC : 0 ≤ C)
    (hg : ∀ a a', ∀ᵐ y ∂ν, ∀ v, magnitude B.shift a a' y v ≤ ENNReal.ofReal C * D a a' y)
    (w : List ι) (y v : Y) :
    |displacement B.shift x x' (B.prefix w y) (B.prefix w v)| ≤
      2 * C * (b ^ w.length * R + E / (1 - b)) := by
  let _ : (ae ν).NeBot := ae_neBot.mpr hν
  obtain ⟨u,hu,hgu⟩ := ((h.iterate hν hb hb' hE hR hD w).and
    (hg (B.back w x) (B.back w x'))).exists
  rw [hs.word]
  exact anchor_bound hC (add_nonneg (mul_nonneg (pow_nonneg hb _) hR)
    (div_nonneg hE (sub_pos.mpr hb').le)) hgu hu y v

end Flows.Framework
