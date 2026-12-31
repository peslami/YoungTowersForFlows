module

public import Flows.Anosov.Scales.ScalesBand
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Transport of circuit times along a passage -/

@[expose] public section
open Set Metric Real Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {n : ℕ} {l x y z u : ℝ}

/-- Transport of one side.
Include the signed endpoint difference of the time shift. -/
theorem side_integral {f p q t : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ uIcc a b, DifferentiableAt ℝ f x)
    (hd : ContinuousOn (deriv f) (uIcc a b))
    (hp : IntervalIntegrable p volume a b) (hq : ContinuousOn q (f '' uIcc a b))
    (ht : ∀ x ∈ uIcc a b, HasDerivAt t (p x - q (f x) * deriv f x) x) :
    (∫ x in a..b, p x) = (∫ x in f a..f b, q x) + (t b - t a) := by
  have hc : ContinuousOn f (uIcc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun x => (q ∘ f) x * deriv f x) volume a b :=
    ((hq.comp hc (mapsTo_image _ _)).mul hd).intervalIntegrable (μ := volume)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt ht (hp.sub hi)
  change (∫ x in a..b, p x - (q ∘ f) x * deriv f x) = _ at h
  rw [intervalIntegral.integral_sub hp hi,
    intervalIntegral.integral_comp_mul_deriv' (fun x hx => (hf x hx).hasDerivAt) hd hq] at h
  exact (sub_eq_iff_eq_add'.mp h)

section
open Band
variable (Q : Band P n l)

/-- Terminal height.
Read the height of the image of a disk point. -/
def Band.height (x y : ℝ) :=
  (flight A Q.U.b (Q.S.W n).b n ((x,y),0)).2

/-- Realization in the final box.
Locate both transported labels in the terminal chart. -/
theorem Band.realized (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d) :
    ((x,y),(0:ℝ)) ∈ domain A Q.U.b (Q.S.W n).b n ∧
    ∀ᶠ w in 𝓝 ((x,y),(0:ℝ)), (flight A Q.U.b (Q.S.W n).b n w).1 =
      (coord Q.S.f n w.1.1,coord Q.S.g n w.1.2) := by
  obtain ⟨hW,_,_,_,hp⟩ := Q.track
  obtain ⟨hf,he⟩ := (hp x (Q.first.ge hx) y (Q.second hy)).2.2
  constructor
  · have h₀ := Q.S.start hf
    rw [hW] at h₀
    exact ⟨he ▸ Q.U.b.map_source h₀.1,(hf.1 n le_rfl).1⟩
  have h := Q.S.iterate hf le_rfl
  rwa [hW,he] at h

/-- Derivative of the terminal height.
Read the vertical component of the flight derivative. -/
theorem Band.height_component (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d)
    (v : ℝ × ℝ) :
    (fderiv ℝ (flight A Q.U.b (Q.S.W n).b n) ((x,y),0) (v,0)).2 =
    A.pull Q.U.b (x,y) v -
      (A.coefficients (Q.S.W n).b).linear (coord Q.S.f n x,coord Q.S.g n y)
        (deriv (coord Q.S.f n) x * v.1,deriv (coord Q.S.g n) y * v.2) := by
  obtain ⟨hz,he⟩ := Q.realized hx hy
  have hf := flight_diff Q.U.adapted (Q.S.W n).adapted hz
  have hd := (P.regular Q.track).1.derivative le_rfl (Q.first.ge hx)
  have hg := Q.regular.derivative le_rfl hy
  have h := form_flight Q.U.adapted (Q.S.W n).adapted hz v
  dsimp only at h
  rw [Passage.projected hf hd.1 hg.1 he (v,0), he.self_of_nhds] at h
  exact (eq_sub_iff_add_eq'.mpr h.symm)


/-- Horizontal derivative.
Differentiate with the stable label fixed. -/
theorem Band.height_x (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d) :
    HasDerivAt (fun t => Q.height t y)
      ((A.coefficients Q.U.b).P x y - (A.coefficients (Q.S.W n).b).P
        (coord Q.S.f n x) (coord Q.S.g n y) * deriv (coord Q.S.f n) x) x := by
  have hf := flight_diff Q.U.adapted (Q.S.W n).adapted (Q.realized hx hy).1
  have hh := hf.hasFDerivAt.snd.comp_hasDerivAt x
    (((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)).prodMk (hasDerivAt_const x (0:ℝ)))
  have he := Q.height_component hx hy (1,0)
  simp [Circulation.Form.linear] at he
  change HasDerivAt _ (A.pull Q.U.b (x,y) (1,0) - _) x
  rw [← he]
  exact hh

/-- Vertical derivative.
Differentiate with the unstable label fixed. -/
theorem Band.height_y (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d) :
    HasDerivAt (fun t => Q.height x t)
      ((A.coefficients Q.U.b).Q x y - (A.coefficients (Q.S.W n).b).Q
        (coord Q.S.f n x) (coord Q.S.g n y) * deriv (coord Q.S.g n) y) y := by
  have hf := flight_diff Q.U.adapted (Q.S.W n).adapted (Q.realized hx hy).1
  have hh := hf.hasFDerivAt.snd.comp_hasDerivAt y
    (((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)).prodMk (hasDerivAt_const y (0:ℝ)))
  have he := Q.height_component hx hy (0,1)
  simp [Circulation.Form.linear] at he
  change HasDerivAt _ (A.pull Q.U.b (x,y) (0,1) - _) y
  rw [← he]
  exact hh

/-- Horizontal side.
Transport the integral on an oriented unstable interval. -/
theorem Band.horizontal_side (hx : x ∈ Icc Q.a Q.b) (hz : z ∈ Icc Q.a Q.b)
    (hy : y ∈ Icc Q.c Q.d) :
    (∫ t in x..z, (A.coefficients Q.U.b).P t y) =
    (∫ t in coord Q.S.f n x..coord Q.S.f n z,
      (A.coefficients (Q.S.W n).b).P t (coord Q.S.g n y)) +
      (Q.height z y - Q.height x y) := by
  have hs : uIcc x z ⊆ Icc Q.a Q.b := ordConnected_Icc.uIcc_subset hx hz
  have hi := Q.first.ge
  have hr := (P.regular Q.track).1
  have hu := full_start (P := P) Q.track (hi hx) (Q.second hy)
  have hv := full_start (P := P) Q.track (hi hz) (Q.second hy)
  have hc := (Q.S.W n).adapted.continuous_coefficients
    (I := labels (Q.S.W n)) (J := labels (Q.S.W n))
    (fun _ h => (Q.S.W n).outer (full_outer (U := Q.S.W n) h))
  refine side_integral (f := coord Q.S.f n) (t := fun t => Q.height t y)
    (p := fun t => (A.coefficients Q.U.b).P t y) (a := x) (b := z)
    (q := fun t => (A.coefficients (Q.S.W n).b).P t (coord Q.S.g n y))
    (fun _ ht => (hr.derivative le_rfl (hi (hs ht))).1)
    ((continuous_derivative hr le_rfl).mono (hs.trans hi))
    ((sides Q.U).horizontal _ hu.1 _ hv.1 _ hu.2) ?_
    (fun t ht => Q.height_x (hs ht) hy)
  change ContinuousOn (Function.uncurry (A.coefficients (Q.S.W n).b).P ∘
    (fun t : ℝ => (t, coord Q.S.g n y))) (coord Q.S.f n '' uIcc x z)
  refine hc.first.comp (continuousOn_id.prodMk
    (continuousOn_const (c := coord Q.S.g n y))) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact full_coord Q.track le_rfl (hi (hs ht)) (Q.second hy)

/-- Vertical side.
Transport the integral on an oriented stable interval. -/
theorem Band.vertical_side (hx : x ∈ Icc Q.a Q.b) (hy : y ∈ Icc Q.c Q.d)
    (hu : u ∈ Icc Q.c Q.d) :
    (∫ t in y..u, (A.coefficients Q.U.b).Q x t) =
    (∫ t in coord Q.S.g n y..coord Q.S.g n u,
      (A.coefficients (Q.S.W n).b).Q (coord Q.S.f n x) t) +
      (Q.height x u - Q.height x y) := by
  have hs : uIcc y u ⊆ Icc Q.c Q.d := ordConnected_Icc.uIcc_subset hy hu
  have hv := full_start (P := P) Q.track (Q.first.ge hx) (Q.second hy)
  have hw := full_start (P := P) Q.track (Q.first.ge hx) (Q.second hu)
  have hc := (Q.S.W n).adapted.continuous_coefficients
    (I := labels (Q.S.W n)) (J := labels (Q.S.W n))
    (fun _ h => (Q.S.W n).outer (full_outer (U := Q.S.W n) h))
  refine side_integral (f := coord Q.S.g n) (t := Q.height x)
    (p := (A.coefficients Q.U.b).Q x) (a := y) (b := u)
    (q := (A.coefficients (Q.S.W n).b).Q (coord Q.S.f n x))
    (fun _ ht => (Q.regular.derivative le_rfl (hs ht)).1)
    ((continuous_derivative Q.regular le_rfl).mono hs)
    ((sides Q.U).vertical _ hv.1 _ hv.2 _ hw.2) ?_
    (fun t ht => Q.height_y hx (hs ht))
  change ContinuousOn (Function.uncurry (A.coefficients (Q.S.W n).b).Q ∘
    (fun t : ℝ => (coord Q.S.f n x, t))) (coord Q.S.g n '' uIcc y u)
  refine hc.second.comp ((continuousOn_const (c := coord Q.S.f n x)).prodMk
    continuousOn_id) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact full_coord Q.track le_rfl (Q.first.ge hx) (Q.second (hs ht))

/-- Circuit transport.
Cancel all terminal height differences around the rectangle. -/
theorem Band.transport_time (hx : x ∈ Icc Q.a Q.b) (hz : z ∈ Icc Q.a Q.b)
    (hy : y ∈ Icc Q.c Q.d) (hu : u ∈ Icc Q.c Q.d) :
    (A.coefficients Q.U.b).time x z y u =
      (A.coefficients (Q.S.W n).b).time (coord Q.S.f n x) (coord Q.S.f n z)
        (coord Q.S.g n y) (coord Q.S.g n u) := by
  unfold Circulation.Form.time
  rw [Q.horizontal_side hx hz hy,Q.horizontal_side hx hz hu,
    Q.vertical_side hx hy hu,Q.vertical_side hz hy hu]
  ring

end
end Flows.Anosov.Scales
