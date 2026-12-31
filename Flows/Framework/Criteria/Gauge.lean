module

public import Mathlib.Basic.ENNReal.Inv

/-! # The single-box gauge in Proposition 4.1

The displacement magnitude `T` and the powered stable distance `d` take values
in the extended nonnegative reals. Only off-diagonal denominators need to be positive.
All estimates are pointwise, so the same bounds apply on the sets of full measure
specified by (F5*).
-/

open scoped ENNReal

@[expose] public section

namespace Flows.Framework

variable {X Y : Type*} (T : X → X → Y → Y → ℝ≥0∞) (d : Y → Y → ℝ≥0∞)

/-- Single-box gauge. The supremum over distinct stable
coordinates can be infinite. An empty supremum is zero. -/
noncomputable def gauge (x x' : X) : ℝ≥0∞ :=
  ⨆ y : Y, ⨆ v : Y, ⨆ (_ : y ≠ v), T x x' y v / d y v

variable (hp : ∀ y v, y ≠ v → d y v ≠ 0) (hl : ∀ y v, d y v ≠ ⊤)
include hp hl

/-- Upper bound. A uniform displacement estimate controls the gauge. -/
theorem gauge_le (x x' : X) (b : ℝ≥0∞)
    (h : ∀ y v, y ≠ v → T x x' y v ≤ b * d y v) : gauge T d x x' ≤ b := by
  refine iSup_le fun y => iSup_le fun v => iSup_le fun hne => ?_
  exact (ENNReal.div_le_iff (hp y v hne) (hl y v)).2 (h y v hne)

/-- Pointwise control. The diagonal is included even when
the gauge is infinite or the stable space is a singleton. -/
theorem displacement_le (hz : ∀ x x' y, T x x' y y = 0) (x x' : X) (y v : Y) :
    T x x' y v ≤ gauge T d x x' * d y v := by
  by_cases h : y = v
  · subst v
    rw [hz]
    exact bot_le
  apply (ENNReal.div_le_iff (hp y v h) (hl y v)).1
  exact le_iSup_of_le y (le_iSup_of_le v (le_iSup_of_le h le_rfl))

/-- Gauge inequality. Diameter at most one suffices. -/
theorem displacement_le_gauge (hz : ∀ x x' y, T x x' y y = 0)
    (hd : ∀ y v, d y v ≤ 1) (x x' : X) (y v : Y) :
    T x x' y v ≤ gauge T d x x' := by
  apply (displacement_le T d hp hl hz x x' y v).trans
  exact (mul_le_mul_right (hd y v) _).trans_eq (mul_one _)

/-- Size in (F5)(a). Both estimates hold for the same triple. -/
theorem gauge_pair (z x x' : X) (b L : ℝ≥0∞)
    (h : ∀ y v, T z x y v ≤ b * L * d y v ∧ T x x' y v ≤ b * d y v) :
    gauge T d z x ≤ b * L ∧ gauge T d x x' ≤ b :=
  ⟨gauge_le T d hp hl z x _ fun y v _ => (h y v).1,
   gauge_le T d hp hl x x' _ fun y v _ => (h y v).2⟩

/-- Contraction. Take the inverse branch `f`, the strip map
`e` and its contraction factor `c` for the powered stable distance. The gauge
is independent of the past, giving the same bound for (F6)(a) and (b). -/
theorem gauge_contract (hz : ∀ x x' y, T x x' y y = 0)
    (f : X → X) (e : Y → Y) (c : ℝ≥0∞)
    (hs : ∀ x x' y v, T (f x) (f x') y v = T x x' (e y) (e v))
    (he : ∀ y v, d (e y) (e v) ≤ c * d y v)
    (x x' : X) : gauge T d (f x) (f x') ≤ c * gauge T d x x' := by
  apply gauge_le T d hp hl
  intro y v _
  rw [hs]
  apply (displacement_le T d hp hl hz x x' (e y) (e v)).trans
  exact (mul_le_mul_right (he y v) _).trans_eq (by ac_rfl)

end Flows.Framework
