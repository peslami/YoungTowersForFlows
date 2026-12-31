module

public import Flows.Anosov.Geometry.CircuitSides
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.IntermediateValue

/-! # From local vanishing to a primitive on a rectangle -/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Circulation.Form

variable (ω : Form) (I J : Set ℝ)

/-- Integrability on coordinate segments.
Require interval integrability at every fixed value of the complementary coordinate. -/
structure Regular : Prop where
  horizontal : ∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J,
    IntervalIntegrable (fun a => ω.P a y) volume x x'
  vertical : ∀ x ∈ I, ∀ y ∈ J, ∀ y' ∈ J,
    IntervalIntegrable (ω.Q x) volume y y'

/-- Zero circulation.
Require that every oriented coordinate rectangle has zero circuit time. -/
def Closed : Prop := ∀ x ∈ I, ∀ x' ∈ I, ∀ y ∈ J, ∀ y' ∈ J, ω.time x x' y y' = 0

variable {ω I J} {x x' y y' : ℝ}

/-- Reversal in the unstable coordinate.
Swap the two unstable endpoints. -/
theorem reverse_x (ω : Form) (x x' y y' : ℝ) :
    ω.time x' x y y' = -ω.time x x' y y' := by
  unfold time
  rw [intervalIntegral.integral_symm x x',intervalIntegral.integral_symm x x']
  ring

/-- Reversal in the stable coordinate.
Swap the two stable endpoints. -/
theorem reverse_y (ω : Form) (x x' y y' : ℝ) :
    ω.time x x' y' y = -ω.time x x' y y' := by
  unfold time
  rw [intervalIntegral.integral_symm y y',intervalIntegral.integral_symm y y']
  ring

/-- Local vanishing on a connected rectangle.
Propagate zero circulation first along the unstable coordinate and then along the stable coordinate. -/
theorem Regular.closed_of_local (h : ω.Regular I J) (hI : IsPreconnected I) (hJ : IsPreconnected J)
    (hl : ∀ x ∈ I, ∀ y ∈ J, ∀ᶠ x' in 𝓝[I] x, ∀ᶠ y' in 𝓝[J] y,
      ω.time x x' y y' = 0) : ω.Closed I J := by
  intro a ha b hb y hy y' hy'
  refine hJ.induction₂ (fun s t => ω.time a b s t = 0) ?_ ?_ ?_ hy hy'
  · intro s hs
    refine hI.induction₂ (fun u v => ∀ᶠ t in 𝓝[J] s, ω.time u v s t = 0)
      (fun u hu => hl u hu s hs) ?_ ?_ ha hb
    · intro u z v hu hz hv h₁ h₂
      filter_upwards [h₁,h₂,self_mem_nhdsWithin] with t e₁ e₂ ht
      rw [ω.split_x u v s t z (h.horizontal u hu z hz s hs) (h.horizontal z hz v hv s hs)
        (h.horizontal u hu z hz t ht) (h.horizontal z hz v hv t ht),e₁,e₂,add_zero]
    · intro u v _ _ he
      filter_upwards [he] with t ht
      rw [reverse_x,ht,neg_zero]
  · intro s z t hs hz ht h₁ h₂
    rw [ω.split_y a b s t z (h.vertical a ha s hs z hz) (h.vertical a ha z hz t ht)
      (h.vertical b hb s hs z hz) (h.vertical b hb z hz t ht),h₁,h₂,add_zero]
  · intro s t _ _ he
    rw [reverse_y,he,neg_zero]

/-- Primitive based at a point.
Integrate along the projected unstable direction first. -/
def primitive (ω : Form) (a b : ℝ) (z : ℝ × ℝ) :=
  (∫ t in a..z.1, ω.P t b) + (∫ t in b..z.2, ω.Q z.1 t)

/-- Exchange of order.
The two orders differ by the circulation around the resulting rectangle. -/
theorem Closed.exchange (hc : ω.Closed I J) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ J)
    (hx : x ∈ I) (hy : y ∈ J) :
    ω.primitive a b (x,y) = (∫ t in b..y, ω.Q a t) + (∫ t in a..x, ω.P t y) := by
  have he := hc a ha x hx b hb y hy
  unfold time at he
  simp only [primitive]
  linarith

/-- Increment of the primitive.
Subtract the expressions based at the same point and use additivity on each interval. -/
theorem Closed.increment (hc : ω.Closed I J) (hr : ω.Regular I J)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ J)
    (hx : x ∈ I) (hy : y ∈ J) (hx' : x' ∈ I) (hy' : y' ∈ J) :
    ω.primitive a b (x',y') - ω.primitive a b (x,y) =
      (∫ t in x..x', ω.P t y) + (∫ t in y..y', ω.Q x' t) := by
  have h₁ : ω.primitive a b (x',y) - ω.primitive a b (x,y) = ∫ t in x..x', ω.P t y := by
    rw [hc.exchange ha hb hx' hy,hc.exchange ha hb hx hy,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hr.horizontal a ha x hx y hy) (hr.horizontal x hx x' hx' y hy)]
    ring
  have h₂ : ω.primitive a b (x',y') - ω.primitive a b (x',y) = ∫ t in y..y', ω.Q x' t := by
    simp only [primitive]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hr.vertical x' hx' b hb y hy) (hr.vertical x' hx' y hy y' hy')]
    ring
  linarith

end Flows.Anosov.Circulation.Form
