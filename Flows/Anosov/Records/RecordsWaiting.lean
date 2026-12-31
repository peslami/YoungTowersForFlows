module

public import Flows.Anosov.Sections.SectionArcCoord
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Waiting for a new record -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} {Q : Set X} {n k : ℕ} {x : X}
    {h : ℕ → X → ℝ} {cell : ℕ → X → Set X} {D : ℝ}

/-- Record.
Allow a tied block maximum at one label. -/
def Record (h : ℕ → X → ℝ) (n : ℕ) (Q : Set X) : Prop :=
  ∃ y ∈ Q, ∀ i ≤ n, h i y ≤ h n y

/-- Late return.
Exclude any later record through the specified block. -/
def Late (h : ℕ → X → ℝ) (cell : ℕ → X → Set X) (n k : ℕ) (x : X) : Prop :=
  ∀ m, n < m → m ≤ n+k → ¬ Record h m (cell m x)

/-- Earlier values.
Use distortion at two times to compare the whole record. -/
theorem Record.earlier (hr : Record h n Q)
    (hd : ∀ i ≤ n, ∀ x ∈ Q, ∀ y ∈ Q, h i x - h i y ≤ D)
    (hx : x ∈ Q) (i : ℕ) (hi : i ≤ n) : h i x ≤ h n x + 2*D := by
  obtain ⟨y,hy,hm⟩ := hr
  linarith only [hd i hi x hx y hy, hd n le_rfl y hy x hx, hm i hi]

/-- Waiting bound.
The last maximum cannot occur in the excluded blocks. -/
theorem Record.wait (hr : Record h n Q)
    (hd : ∀ i ≤ n, ∀ x ∈ Q, ∀ y ∈ Q, h i x - h i y ≤ D)
    (hx : x ∈ Q) (hc : ∀ i, x ∈ cell i x) (hl : Late h cell n k x) :
    h (n+k) x ≤ h n x + 2*D := by
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image (Finset.range (n+k+1))
    (fun i => h i x) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have hm' := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have hi : m ≤ n := by
    by_contra! hn
    exact hl m hn hm' ⟨x,hc m,fun i hi =>
      hmax i (Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans hm')))⟩
  exact (hmax (n+k) (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans (hr.earlier hd hx m hi)

end Flows.Anosov.Records
