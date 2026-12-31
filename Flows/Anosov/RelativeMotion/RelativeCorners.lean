module

public import Flows.Anosov.RelativeMotion.RelativeLocalRectangles

/-! # Signs at the corners of half-open cells -/

@[expose] public section
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
variable {a b c d : ℝ} {R : Set (ℝ × ℝ)}

/-- Half-open cells.
Use two intervals open at their lower endpoints. -/
def cells : Set (Set (ℝ × ℝ)) :=
  rectangles {s | ∃ a b : ℝ, a ≤ b ∧ s = Ioc a b} {s | ∃ c d : ℝ, c ≤ d ∧ s = Ioc c d}

/-- Indicator.
Read membership as a real number. -/
def mark (R : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  R.indicator (fun _ => 1) p

/-- Mixed difference.
Take a common step in each coordinate. -/
def mixedIndicator (R : Set (ℝ × ℝ)) (p : ℝ × ℝ) (h : ℝ) : ℝ :=
  mark R p - mark R (p.1+h,p.2) - mark R (p.1,p.2+h) + mark R (p.1+h,p.2+h)

/-- Corner coefficient.
Record the limiting mixed difference. -/
def corner (R : Set (ℝ × ℝ)) (p : ℝ × ℝ) :=
  limUnder (𝓝[>] (0:ℝ)) (mixedIndicator R p)

/-- Endpoint step.
Evaluate one jump of a half-line indicator. -/
theorem step_endpoint (a x : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, (if a < x+h then (1:ℝ) else 0) - (if a < x then 1 else 0) =
      if x = a then 1 else 0 := by
  rcases lt_trichotomy x a with h|h|h
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with t ht
    simp [show ¬ a < x+t by linarith [ht.2],h.not_gt,h.ne]
  · subst x
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [show 0 < t from ht]
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [show a < x+t by linarith [show 0 < t from ht],h,h.ne']

/-- Interval step.
Subtract the two endpoint jumps. -/
theorem step_interval (hab : a ≤ b) (x : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, (if x ∈ Ioc a b then (1:ℝ) else 0) -
      (if x+h ∈ Ioc a b then 1 else 0) =
      (if x = b then 1 else 0) - (if x = a then 1 else 0) := by
  have he (s : ℝ) : (if s ∈ Ioc a b then (1:ℝ) else 0) =
      (if a < s then 1 else 0) - (if b < s then 1 else 0) := by
    by_cases h : b < s
    · simp [mem_Ioc,h.not_ge,hab.trans_lt h,h]
    simp [mem_Ioc,le_of_not_gt h,h]
  filter_upwards [step_endpoint a x,step_endpoint b x] with h ha hb
  rw [he,he,← ha,← hb]
  ring

/-- Corner formula.
Multiply the two signed endpoint differences. -/
theorem corner_eventually (hab : a ≤ b) (hcd : c ≤ d) (p : ℝ × ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), mixedIndicator (Ioc a b ×ˢ Ioc c d) p h =
      ((if p.1 = b then 1 else 0) - (if p.1 = a then 1 else 0)) *
      ((if p.2 = d then 1 else 0) - (if p.2 = c then 1 else 0)) := by
  classical
  have he (u v : ℝ) : mark (Ioc a b ×ˢ Ioc c d) (u,v) =
      (if u ∈ Ioc a b then 1 else 0) * (if v ∈ Ioc c d then 1 else 0) := by
    simp only [mark,indicator,mem_prod]
    by_cases hu : u ∈ Ioc a b <;> by_cases hv : v ∈ Ioc c d <;> simp [hu,hv]
  filter_upwards [step_interval hab p.1,step_interval hcd p.2] with h ha hb
  rw [← ha,← hb,mixedIndicator]
  rcases p with ⟨u,v⟩
  simp only [he]
  ring

end Flows.Anosov.Relative
