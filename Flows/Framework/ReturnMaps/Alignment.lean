module

public import ErgodicTheory.Suspension.Invariance
public import Flows.Framework.Displacement.Displacement

/-! # Moving the two origins on a return rectangle

An alignment time is evaluated on points of a common plaque. The
coordinate held fixed is the first argument of each alignment function.
The return time between section points is a real number and may be
signed in the identities below.
-/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework
variable {X Y M ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace M]
    {ψ : BorelFlow M}

/-- Rectangle return. The map on the rectangle
and its time are represented by measurable functions. The identities
are imposed on the strips, with no first-return requirement. -/
structure RectangleReturn (ψ : BorelFlow M) (X Y ι : Type*) [MeasurableSpace X]
    [MeasurableSpace Y] where
  point : X × Y → M
  R : X × Y → X × Y
  t : X × Y → ℝ
  strip : ι → Set X
  F : X → X
  e : ι → Y → Y
  point_measurable : Measurable point
  map_measurable : Measurable R
  time_measurable : Measurable t
  branch : ∀ i x, x ∈ strip i → ∀ y, R (x,y) = (F x,e i y)
  returns : ∀ i x, x ∈ strip i → ∀ y, ψ.act (t (x,y)) (point (x,y)) = point (R (x,y))

variable {D : RectangleReturn ψ X Y ι}

/-- Alignment times. The stable alignment holds
the future fixed and the unstable alignment holds the past fixed.
The two reference coordinates and the real offset are arbitrary. -/
structure Alignment (D : RectangleReturn ψ X Y ι) where
  s : X → Y → Y → ℝ
  u : Y → X → X → ℝ
  stable_measurable : Measurable fun p : X × Y × Y => s p.1 p.2.1 p.2.2
  unstable_measurable : Measurable fun p : Y × X × X => u p.1 p.2.1 p.2.2
  K : ℝ
  stable_bound : ∀ x y v, |s x y v| ≤ K
  unstable_bound : ∀ y x z, |u y x z| ≤ K
  stable_add : ∀ x y v w, s x y w = s x y v + s x v w
  unstable_add : ∀ y x z a, u y x a = u y x z + u y z a
  stable_return : ∀ i x, x ∈ D.strip i → ∀ y v,
    s (D.F x) (D.e i y) (D.e i v) = s x y v + D.t (x,y) - D.t (x,v)
  unstable_return : ∀ i x z, x ∈ D.strip i → z ∈ D.strip i → ∀ y,
    u (D.e i y) (D.F x) (D.F z) = u y x z + D.t (x,y) - D.t (z,y)
  x₀ : X
  y₀ : Y
  offset : ℝ

namespace Alignment
variable (H : Alignment D)

/-- Stable displacement from the section. The
reference past lies on the same stable plaque. -/
def A (p : X × Y) : ℝ := H.s p.1 H.y₀ p.2

/-- Unstable displacement from the section. The
constant offset is subtracted at every point. -/
noncomputable def U (p : X × Y) : ℝ := H.u p.2 H.x₀ p.1 - H.offset

/-- Time shift. Displacement from the unstable
origin to the stable origin is the difference of the two shifts. -/
noncomputable def shift (x : X) (y : Y) : ℝ := H.A (x,y) - H.U (x,y)

/-- Stable origin. Flow from the section using
the stable alignment. -/
def stable (p : X × Y) : M := ψ.act (H.A p) (D.point p)

/-- Unstable origin. Flow from the section using
the unstable alignment and the chosen offset. -/
noncomputable def unstable (p : X × Y) : M := ψ.act (H.U p) (D.point p)

/-- Measurability of both displacements. Fixing the
reference coordinates gives measurable sections. -/
theorem measurable_offsets : Measurable H.A ∧ Measurable H.U :=
  ⟨H.stable_measurable.comp (measurable_fst.prodMk
      ((measurable_const (a := H.y₀)).prodMk measurable_snd)),
    (H.unstable_measurable.comp (measurable_snd.prodMk
      ((measurable_const (a := H.x₀)).prodMk measurable_fst))).sub measurable_const⟩

/-- Borel origins and shift. Joint measurability of
the flow allows variable times. -/
theorem measurable_origins : Measurable H.stable ∧ Measurable H.unstable ∧
    Measurable (uncurry H.shift) :=
  ⟨ψ.measurable.comp (H.measurable_offsets.1.prodMk D.point_measurable),
    ψ.measurable.comp (H.measurable_offsets.2.prodMk D.point_measurable),
    H.measurable_offsets.1.sub H.measurable_offsets.2⟩

/-- Bounds. The offset affects the unstable origin
and the bound for the time shift. -/
theorem bounds (p : X × Y) : |H.A p| ≤ H.K ∧ |H.U p| ≤ H.K + |H.offset| ∧
    |H.shift p.1 p.2| ≤ H.K + (H.K + |H.offset|) := by
  have ha : |H.A p| ≤ H.K := H.stable_bound _ _ _
  have hu : |H.U p| ≤ H.K + |H.offset| :=
    (abs_sub _ _).trans (add_le_add_left (H.unstable_bound _ _ _) _)
  exact ⟨ha,hu,(abs_sub _ _).trans (add_le_add ha hu)⟩

/-- For Lemma 2.8. Change of origins. The equality holds at each
point, including periodic orbits. -/
theorem origin (x : X) (y : Y) :
    H.stable (x,y) = ψ.act (H.shift x y) (H.unstable (x,y)) := by
  rw [stable,unstable,shift,← ψ.add,sub_add_cancel]

/-- For Lemma 2.8. Circuit. Follow the unstable, stable, unstable
and stable plaques in that order. The reference offset cancels. -/
theorem circuit (x z : X) (y v : Y) :
    displacement H.shift x z y v = H.u y x z + H.s z y v + H.u v z x + H.s x v y := by
  unfold displacement shift A U
  dsimp only
  linarith only [H.unstable_add y H.x₀ x z,H.stable_add z H.y₀ y v,
    H.unstable_add v H.x₀ z x,H.stable_add x H.y₀ v y]

end Alignment
end Flows.Framework
