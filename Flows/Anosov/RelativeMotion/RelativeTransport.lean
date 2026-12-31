module

public import Flows.Anosov.RelativeMotion.RelativeStableForm

/-! # Iterated pullback in the stable label -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {n i : ℕ} {S : Itinerary A n} {x z r m H η : ℝ}
    {s : Finset (Box A)} {U : Box A} {R : Slice U n r}

/-- Pulled back coefficient.
Multiply the stable coefficient by the accumulated stable derivative. -/
def pulled (S : Itinerary A n) (i : ℕ) (x z : ℝ) :=
  deriv (coord S.g i) z * vertical (S.W i) (coord S.f i x) (coord S.g i z)

/-- Pulled back time derivative.
Include the stable derivative up to the given step. -/
def partialTime (S : Itinerary A n) (i : ℕ) (x z : ℝ) :=
  deriv (coord S.g i) z * Mixed.dy (S.a i) (coord S.f i x,coord S.g i z)

/-- Successive pullbacks.
Apply the chain rule in the stable coordinate. -/
theorem pull_step (hS : R.Tracks s S)
    (hg : Passage.Regular S.g R.J n m H η)
    (hi : i < n) (hx : x ∈ R.I) (hz : z ∈ R.J) :
    pulled S i x z = partialTime S i x z + pulled S (i+1) x z := by
  have he := vertical_at hi (hS.realized hi.le hx hz)
  unfold pulled partialTime
  rw [he,show coord S.g (i+1) = S.g i ∘ coord S.g i from rfl,
    show coord S.f (i+1) = S.f i ∘ coord S.f i from rfl,deriv_comp z (hg.diff i hi z hz)
    (hg.derivative hi.le hz).1,Function.comp_apply,Function.comp_apply]
  ring

/-- Exact transport identity.
Retain the term at the terminal disk. -/
theorem transport (hS : R.Tracks s S)
    (hg : Passage.Regular S.g R.J n m H η)
    (hi : i ≤ n) (hx : x ∈ R.I) (hz : z ∈ R.J) :
    vertical U x z = ∑ j ∈ Finset.range i, partialTime S j x z + pulled S i x z := by
  induction i with
  | zero => simp [pulled,coord,hS.1]
  | succ i ih =>
    rw [ih (by omega),pull_step hS hg (show i < n from hi) hx hz,Finset.sum_range_succ,add_assoc]

end Flows.Anosov.Relative
