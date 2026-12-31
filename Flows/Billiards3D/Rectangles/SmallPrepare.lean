import Flows.Billiards3D.Rectangles.SmallNearby
import Flows.Billiards3D.Rectangles.SmallSlopeData

/-! # SmallPrepare -/

open Billiard3D Real Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {β a K D e C lam : ℝ}

open Curvature
open scoped RealInnerProductSpace

/-- The two slope estimates at a fixed incidence
exponent and lower cosine coefficient. -/
def SlopeEstimate (T : Table) (β b c B : ℝ) : Prop :=
    ∀ m : ℕ, ∀ z w u : Orbit T, Slow z β b → Slow w β b → Slow u β b →
      Agree z w (Icc (-(m:ℤ)) m) → Agree z u (Icc (-(m:ℤ)) m) →
      (Agree w u (Iic 0) →
        ‖dv w u 0 - unstable z 0 (transverse (z.v 0) (dq w u 0))‖ ≤ B*exp (-c*m)*‖dq w u 0‖) ∧
      (Agree w u (Ici 0) →
        ‖dv w u 0 - stable z 0 (transverse (z.v 0) (dq w u 0))‖ ≤ B*exp (-c*m)*‖dq w u 0‖)

/-- The clearance tests give the same cosine
coefficient at all points of the block. -/
theorem Coded.slow_on_block [BorelSpace M] {n₀ N : ℕ} {ref : Orbit T}
    (d : Coded S ref β n₀ N C lam) (p : d.block.I × d.block.J) :
    Slow (d.block.orbitAt p) β (exp (-β*(n₀+1))) := by
  intro i
  let w := d.block.orbitAt p
  have hs := ((d.inQ p).2.clearance d.exponent i).2.1
  change exp (-β*(n₀+1)) * exp (-β*|(i:ℝ)|) ≤ ⟪w.v (i+0),w.radial (i+0)⟫ / w.radius (i+0) at hs
  rw [add_zero] at hs
  rw [Orbit.cosine,Orbit.normal,real_inner_smul_right,← div_eq_inv_mul]
  exact hs

namespace Block
variable {b c B r t : ℝ} {I : Set A.I} {J : Set A.J} {z : A.I × A.J}
    {H : A.I × A.J → ℝ} {m : ℕ}

/-- Apply both slope estimates on the full product
using the common central word about one point of the cube. -/
theorem Nearby.slopes (h : A.Nearby z I J r) (h₁ : A.Q1 H C)
    (hs : ∀ p, Slow (A.orbitAt p) β b)
    (hf : SlopeEstimate T β b c B) (hb : 0 ≤ B)
    (ht : B*exp (-c*m) ≤ t)
    (ha : ∀ x ∈ I, ∀ y ∈ J,
      Agree (A.orbitAt z) (A.orbitAt (x,y)) (Icc (-(m:ℤ)) m)) :
    A.SlopeData (A.orbitAt z) I J β b r (t*r) := by
  have hu := (show 0 ≤ B*exp (-c*m) by positivity).trans ht
  refine ⟨fun x _ y _ => hs (x,y),h.position,h.velocity,h.chord,?_,?_⟩
  · intro x hx x' hx' y hy
    have hg := (hf m _ _ _ (hs z) (hs (x,y)) (hs (x',y))
      (ha x hx y hy) (ha x' hx' y hy)).1 (h₁.2.1 y x x')
    exact hg.trans (mul_le_mul ht (h.chord x hx x' hx' y hy y hy) (norm_nonneg _) hu)
  intro x hx y hy v hv
  have hg := (hf m _ _ _ (hs z) (hs (x,y)) (hs (x,v))
    (ha x hx y hy) (ha x hx v hv)).2 (h₁.1 x y v)
  exact hg.trans (mul_le_mul ht (h.chord x hx x hx y hy v hv) (norm_nonneg _) hu)

end Block

end Flows.Billiards3D.Section
