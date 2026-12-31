module

public import Flows.Anosov.Scales.ScalesProjection

/-! # Signed circuit transport at an arbitrary real time. -/
@[expose] public section
open Set Metric Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U W : Box A} {T r x y : ℝ} {p : ℝ × ℝ}
variable {z u : ℝ}

/-- Terminal height. -/
def projected_height (U W : Box A) (T x y : ℝ) :=
  (flight A U.b W.b T ((x,y),0)).2

local notation "φ" => firstMap A U.b W.b T (p,0)
local notation "ψ" => secondMap A U.b W.b T (p,0)

/-- Height component on the neighborhood. -/
theorem Projects.component (h : Projects U W T p r)
    (hx : x ∈ ball p.1 r) (hy : y ∈ ball p.2 r) (v : ℝ × ℝ) :
    (fderiv ℝ (flight A U.b W.b T) ((x,y),0) (v,0)).2 =
    A.pull U.b (x,y) v - (A.coefficients W.b).linear (φ x,ψ y)
      (deriv φ x * v.1,deriv ψ y * v.2) := by
  have ht := at_zero (p := p) hx hy
  have hf := flight_diff U.adapted W.adapted (h ht)
  obtain ⟨ha,hb⟩ := h.regular hx hy
  have he : ∀ᶠ w in 𝓝 ((x,y),(0:ℝ)), (flight A U.b W.b T w).1 = (φ w.1.1,ψ w.1.2) :=
    by filter_upwards [isOpen_ball.mem_nhds ht] with w hw using h.read hw
  have hh := form_flight U.adapted W.adapted (h ht) v
  dsimp only at hh
  rw [Passage.projected hf (ha.differentiableAt one_ne_zero)
    (hb.differentiableAt one_ne_zero) he (v,0), h.read ht] at hh
  exact eq_sub_iff_add_eq'.mpr hh.symm

/-- Partial derivatives of the height. -/
theorem Projects.partials (h : Projects U W T p r)
    (hx : x ∈ ball p.1 r) (hy : y ∈ ball p.2 r) :
    HasDerivAt (fun t => projected_height U W T t y)
      ((A.coefficients U.b).P x y - (A.coefficients W.b).P (φ x) (ψ y) * deriv φ x) x ∧
    HasDerivAt (projected_height U W T x)
      ((A.coefficients U.b).Q x y - (A.coefficients W.b).Q (φ x) (ψ y) * deriv ψ y) y := by
  have hf := flight_diff U.adapted W.adapted (h (at_zero hx hy))
  constructor
  · have he := h.component hx hy (1,0)
    simp [Circulation.Form.linear] at he
    change HasDerivAt _ (A.pull U.b (x,y) (1,0) - _) x
    rw [← he]
    exact hf.hasFDerivAt.snd.comp_hasDerivAt x
      (((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)).prodMk (hasDerivAt_const x (0:ℝ)))
  have he := h.component hx hy (0,1)
  simp [Circulation.Form.linear] at he
  change HasDerivAt _ (A.pull U.b (x,y) (0,1) - _) y
  rw [← he]
  exact hf.hasFDerivAt.snd.comp_hasDerivAt y
    (((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)).prodMk (hasDerivAt_const y (0:ℝ)))

/-- Horizontal side under a fixed real flight. -/
theorem Projects.horizontal (h : Projects U W T p r)
    (hx : x ∈ ball p.1 r) (hz : z ∈ ball p.1 r) (hy : y ∈ ball p.2 r) :
    (∫ t in x..z, (A.coefficients U.b).P t y) =
      (∫ t in φ x..φ z, (A.coefficients W.b).P t (ψ y)) +
        (projected_height U W T z y - projected_height U W T x y) := by
  have hi : OrdConnected (ball p.1 r) := convex_iff_ordConnected.mp (convex_ball _ _)
  have hj : OrdConnected (ball p.2 r) := convex_iff_ordConnected.mp (convex_ball _ _)
  have hs := hi.uIcc_subset hx hz
  refine side_integral (f := φ) (t := fun t => projected_height U W T t y)
    (p := fun t => (A.coefficients U.b).P t y) (a := x) (b := z)
    (q := fun t => (A.coefficients W.b).P t (ψ y))
    (fun _ ht => (h.regular (hs ht) hy).1.differentiableAt one_ne_zero)
    (fun _ ht => ((h.regular (hs ht) hy).1.derivWithin (m := 0)
      (by simp)).continuousAt.continuousWithinAt)
    ((h.forms.1.regular hi hj).horizontal _ hx _ hz _ hy) ?_
    (fun t ht => (h.partials (hs ht) hy).1)
  change ContinuousOn (Function.uncurry (A.coefficients W.b).P ∘
    (fun t : ℝ => (t, ψ y))) (φ '' uIcc x z)
  refine h.forms.2.first.comp (continuousOn_id.prodMk (continuousOn_const (c := ψ y))) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨⟨t,hs ht,rfl⟩,⟨y,hy,rfl⟩⟩

/-- Vertical side under a fixed real flight. -/
theorem Projects.vertical (h : Projects U W T p r)
    (hx : x ∈ ball p.1 r) (hy : y ∈ ball p.2 r) (hu : u ∈ ball p.2 r) :
    (∫ t in y..u, (A.coefficients U.b).Q x t) =
      (∫ t in ψ y..ψ u, (A.coefficients W.b).Q (φ x) t) +
        (projected_height U W T x u - projected_height U W T x y) := by
  have hi : OrdConnected (ball p.1 r) := convex_iff_ordConnected.mp (convex_ball _ _)
  have hj : OrdConnected (ball p.2 r) := convex_iff_ordConnected.mp (convex_ball _ _)
  have hs := hj.uIcc_subset hy hu
  refine side_integral (f := ψ) (t := projected_height U W T x)
    (p := (A.coefficients U.b).Q x) (a := y) (b := u)
    (q := (A.coefficients W.b).Q (φ x))
    (fun _ ht => (h.regular hx (hs ht)).2.differentiableAt one_ne_zero)
    (fun _ ht => ((h.regular hx (hs ht)).2.derivWithin (m := 0)
      (by simp)).continuousAt.continuousWithinAt)
    ((h.forms.1.regular hi hj).vertical _ hx _ hy _ hu) ?_
    (fun t ht => (h.partials hx (hs ht)).2)
  change ContinuousOn (Function.uncurry (A.coefficients W.b).Q ∘
    (fun t : ℝ => (φ x,t))) (ψ '' uIcc y u)
  refine h.forms.2.second.comp ((continuousOn_const (c := φ x)).prodMk continuousOn_id) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨⟨x,hx,rfl⟩,⟨t,hs ht,rfl⟩⟩

/-- Circuit transport between the two disks.
The interpolating flight has fixed real time. The endpoint
order is retained, even when one coordinate reverses. -/
theorem Projects.transport (h : Projects U W T p r)
    (hx : x ∈ ball p.1 r) (hz : z ∈ ball p.1 r) (hy : y ∈ ball p.2 r) (hu : u ∈ ball p.2 r) :
    (A.coefficients U.b).time x z y u =
      (A.coefficients W.b).time (φ x) (φ z) (ψ y) (ψ u) := by
  unfold Circulation.Form.time
  rw [h.horizontal hx hz hy,h.horizontal hx hz hu,h.vertical hx hy hu,h.vertical hz hy hu]
  ring

end Flows.Anosov.Scales
