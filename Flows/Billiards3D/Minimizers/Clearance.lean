import Flows.Billiards3D.Exchange.Follow

/-! # Squared clearance on a perturbed flight

The longitudinal discrepancy is only required to be uniformly small.
Only the transverse error, together with the change in direction,
needs to be small relative to the prescribed margin. -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table}

/-- The squared clearance from every third scatterer along a reference flight. -/
def RefClear (w : Orbit T) (i : ℤ) (m : ℝ) : Prop :=
  ∀ z : Fin T.k × (Fin 3 → ℤ), z ≠ w.ball i → z ≠ w.ball (i+1) →
    ∀ t ∈ Icc 0 (w.length i), m ≤ ‖w.q i + t • w.v i - T.ctr z.1 z.2‖^2 - (T.radius z.1)^2

/-- The corresponding margin on the whole perturbed flight, using the
reference labels only to specify which two obstacles to exclude. -/
def PolyClear (w : Orbit T) (x : Positions) (i : ℤ) (m : ℝ) : Prop :=
  ∀ z : Fin T.k × (Fin 3 → ℤ), z ≠ w.ball i → z ≠ w.ball (i+1) →
    ∀ t ∈ Icc 0 (length x i), m ≤ ‖x i + t • velocity x i - T.ctr z.1 z.2‖^2 - (T.radius z.1)^2

/-- The perturbed length can exceed the original by at most the sum
of the two endpoint discrepancies. -/
private theorem length_error {w : Orbit T} {x : Positions} {i : ℤ} {ε : ℝ}
    (hl : ‖a w x i‖ ≤ ε) (hr : ‖a w x (i+1)‖ ≤ ε) :
    length x i ≤ w.length i + 2*ε := by
  have h : ‖w.q (i+1) - w.q i‖ = w.length i := by
    rw [w.flight i, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (w.length_pos i), w.v_unit, mul_one]
  unfold a at hl hr
  have hp := norm_sub_le_norm_sub_add_norm_sub (x (i+1)) (w.q (i+1)) (x i)
  have hq := norm_sub_le_norm_sub_add_norm_sub (w.q (i+1)) (w.q i) (x i)
  rw [norm_sub_rev (w.q i) (x i)] at hq
  unfold length
  linarith only [hl,hr,h,hp,hq]

/-- Projecting onto a unit line minimizes the distance to the line. -/
private theorem project_bound (y q v : E3) (t : ℝ) (hv : ‖v‖ = 1) :
    ‖y - (q + ⟪v,y-q⟫ • v)‖ ≤ ‖y - (q + t • v)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [← sub_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul, hv, mul_one,
    Real.norm_eq_abs, sq_abs, real_inner_comm (y-q) v]
  nlinarith only [sq_nonneg (t - ⟪y-q,v⟫)]

/-- Transfer the squared margin without an upper bound on the distance to
the tested center. Only points close to the obstacle require comparison. -/
private theorem bounded_loss {R ρ m e : ℝ} (p q y : E3)
    (hr : 0 < ρ) (hb : ρ ≤ R) (hm : m ≤ 1)
    (he : 0 ≤ e) (hu : e ≤ 1) (hc : 2*(2*R+3)*e ≤ m)
    (hp : m ≤ ‖p-q‖^2 - ρ^2) (hy : ‖y-p‖ ≤ e) :
    m/2 ≤ ‖y-q‖^2 - ρ^2 := by
  by_cases h : ρ + 1 ≤ ‖y-q‖
  · nlinarith only [hm, hr, pow_le_pow_left₀ (by positivity : 0 ≤ ρ + 1) h 2]
  have hd := norm_sub_le_norm_sub_add_norm_sub p y q
  rw [norm_sub_rev p y] at hd
  have ht : ‖p-q‖ ≤ ‖y-q‖ + e := by linarith only [hd,hy]
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hh := mul_le_mul_of_nonneg_right (show 2*‖y-q‖ + e ≤ 2*R+3 by linarith only [h,hb,hu]) he
  linarith only [hh,hc,hs,hp]

/-- Near either endpoint the fixed gap to the third ball suffices. -/
private theorem end_clear {δ m : ℝ} (hd : T.SepBound δ) (w : Orbit T)
    (j : ℤ) (z : Fin T.k × (Fin 3 → ℤ)) (hz : z ≠ w.ball j)
    (y : E3) (hy : ‖y - w.q j‖ ≤ δ / 2) (hm : m ≤ δ^2 / 2) :
    m/2 ≤ ‖y - T.ctr z.1 z.2‖^2 - (T.radius z.1)^2 := by
  have h1 := hd.2 (w.ball j).1 z.1 (w.ball j).2 z.2 (Ne.symm hz)
  have h2 := norm_sub_le_norm_sub_add_norm_sub
    (T.ctr (w.ball j).1 (w.ball j).2) (w.q j) (T.ctr z.1 z.2)
  rw [norm_sub_rev _ (w.q j)] at h2
  have h3 : ‖w.q j - T.ctr (w.ball j).1 (w.ball j).2‖ = T.radius (w.ball j).1 := w.sphere j
  have h4 := norm_sub_le_norm_sub_add_norm_sub (w.q j) y (T.ctr z.1 z.2)
  rw [norm_sub_rev _ y] at h4
  have ha : T.radius z.1 + δ/2 ≤ ‖y - T.ctr z.1 z.2‖ := by
    linarith only [h1,h2,h3,h4,hy]
  have hr := T.radius_pos z.1
  have hδ := hd.1
  nlinarith only [mul_pos hr hδ,hm,pow_le_pow_left₀ (by positivity) ha 2]

/-- A scalar witness for the initial projected error yields a bound at
every point, and hence also at the perpendicular foot of that point. -/
private theorem project_flight {w : Orbit T} {x : Positions} {i : ℤ} {D t : ℝ}
    (hv : ‖b w x i‖ ≤ D) (hp : ∃ s : ℝ, ‖a w x i - s • w.v i‖ ≤ D)
    (ht : 0 ≤ t) :
    let y := x i + t • velocity x i
    ‖y - (w.q i + ⟪w.v i,y-w.q i⟫ • w.v i)‖ ≤ (1+t)*D := by
  obtain ⟨s,hs⟩ := hp
  intro y
  refine (project_bound y (w.q i) (w.v i) (s+t) (w.v_unit i)).trans ?_
  rw [show y - (w.q i + (s+t) • w.v i) =
      (a w x i - s • w.v i) + t • b w x i by
        unfold y a b
        rw [add_smul,smul_sub]
        abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, add_mul, one_mul]
  exact add_le_add hs (mul_le_mul_of_nonneg_left hv ht)

/-- The longitudinal coordinate changes by at most the initial
displacement plus the accumulated velocity discrepancy. -/
private theorem along_flight {w : Orbit T} {x : Positions} {i : ℤ} {D ε t : ℝ}
    (hv : ‖b w x i‖ ≤ D) (hl : ‖a w x i‖ ≤ ε) (ht : 0 ≤ t) :
    |⟪w.v i, x i + t • velocity x i - w.q i⟫ - t| ≤ ε + t*D := by
  have he : ⟪w.v i, x i + t • velocity x i - w.q i⟫ - t =
      ⟪w.v i, a w x i + t • b w x i⟫ := by
    unfold a b
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,inner_add_right,inner_sub_right,
      real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,w.v_unit]
    ring
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [w.v_unit,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  exact add_le_add hl (mul_le_mul_of_nonneg_left hv ht)

/-- A linear bound on the projected displacement and velocity errors
preserves half the squared margin against every third scatterer.
Neither endpoint is assumed to be a reflection of the polygon. -/
theorem clear_leg (d : Control T) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ∀ (w : Orbit T) (x : Positions) (i : ℤ) (D m : ℝ),
      ‖a w x i‖ ≤ ε → ‖a w x (i+1)‖ ≤ ε → ‖b w x i‖ ≤ D →
      (∃ t : ℝ, ‖a w x i - t • w.v i‖ ≤ D) → C*D ≤ m →
      0 < m → m ≤ ε → RefClear w i m → PolyClear w x i (m/2) := by
  obtain ⟨δ,hd⟩ := T.exists_sepBound
  have hδ := hd.1
  have hL := d.upper_pos
  have hR := d.radius_pos
  let ε := min 1 (min (δ/10) (δ^2/2))
  let C := 2*(2*d.R+3)*(d.L+3)
  have hC : 1 ≤ C := by unfold C; nlinarith only [hL,hR,mul_pos hR hL]
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨C,ε,hC,hε,?_⟩
  intro w x i D m hl hr hv hp hc _hm hu hclear z hz hz' t ht
  have hs : ε ≤ 1 := min_le_left _ _
  have hsmall : ε ≤ δ/10 := (min_le_right _ _).trans (min_le_left _ _)
  have hm : m ≤ δ^2/2 := hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  have htL := ht.2.trans (length_error hl hr)
  have hD : 0 ≤ D := (norm_nonneg _).trans hv
  have hDL : (1+t)*D ≤ (d.L+3)*D :=
    mul_le_mul_of_nonneg_right (by linarith only [htL,d.upper w i,hs]) hD
  have he : 0 ≤ (d.L+3)*D := by positivity
  have he' : 2*(2*d.R+3)*((d.L+3)*D) ≤ m := by
    rw [← mul_assoc]; exact hc
  have heε : (d.L+3)*D ≤ ε := by
    nlinarith only [he',hu,he,mul_nonneg hR.le he]
  let y := x i + t • velocity x i
  let u := ⟪w.v i,y - w.q i⟫
  have hy : ‖y - (w.q i + u • w.v i)‖ ≤ (d.L+3)*D :=
    (project_flight hv hp ht.1).trans hDL
  have hlong : |u-t| ≤ ε+t*D := along_flight hv hl ht.1
  change m/2 ≤ ‖y - T.ctr z.1 z.2‖^2 - _
  by_cases h0 : u < 0
  · have ho : -u ≤ 2*ε := by
      linarith only [(abs_le.mp hlong).1,hDL,heε,ht.1,hD]
    apply end_clear hd w i z hz y _ hm
    have ht' := norm_sub_le_norm_sub_add_norm_sub y (w.q i + u • w.v i) (w.q i)
    rw [add_sub_cancel_left, norm_smul, w.v_unit, mul_one, Real.norm_eq_abs, abs_of_neg h0] at ht'
    linarith only [ht',hy,ho,heε,hsmall,hδ]
  by_cases h1 : w.length i < u
  · have ho : u - w.length i ≤ 4*ε := by
      linarith only [(abs_le.mp hlong).2,hDL,heε,htL,hD]
    apply end_clear hd w (i+1) z hz' y _ hm
    have ht' := norm_sub_le_norm_sub_add_norm_sub y (w.q i + u • w.v i) (w.q (i+1))
    rw [w.flight i, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, w.v_unit, mul_one,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h1)] at ht'
    rw [w.flight i]
    linarith only [ht',hy,ho,heε,hsmall]
  exact bounded_loss _ _ _ (T.radius_pos z.1) (d.radius z.1) (hu.trans hs) he
    (heε.trans hs) he' (hclear z hz hz' u ⟨le_of_not_gt h0,le_of_not_gt h1⟩) hy

end Flows.Billiards3D.Section.Polygon
