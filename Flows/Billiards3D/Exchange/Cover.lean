import Flows.Billiards3D.Exchange.Trigger

/-! # Cover -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}

open Motion
namespace Cutoff

local notation "X" => E3 × E3
variable {c : TableConst} {x y : X} {s A : ℝ}
variable (w : Orbit T) (i : ℤ)

/-- A single coefficient for the next ball and all other balls. -/
def scale (c : TableConst) :=
  max (2*c.κ⁻¹+1) ((c.κ⁻¹)^2 / min 1 c.sf)

/-- Scale pos. -/
theorem scale_pos (c : TableConst) : 0 < scale c :=
  lt_of_lt_of_le (by have := c.κ_pos; positivity) (le_max_left _ _)

/-- The next sphere triggers the test at small incidence,
and at every incidence above the chosen cutoff scale. -/
theorem next_ball (hc : T.IsConst c) (hf : c.sf = Section.offset T)
    (h : w.cosine (i+1) < s ∨ c.sf ≤ s) :
    w.atSection i ∈ band T c (scale c*s) := by
  let b := w.ball (i+1)
  let o := T.ctr b.1 b.2
  let r := w.radius (i+1)
  let p := w.cosine (i+1)
  have hr : 0 < r := w.radius_pos _
  have hp : 0 < p := w.cosine_pos _
  have hp' : p ≤ 1 := w.cosine_le_one _
  have hr' : r ≤ c.κ⁻¹ := hc.radius_le _
  have hv : ‖(w.col i).2‖ = 1 := w.v_unit _
  have hx : (flow0 (w.length i) (w.col i)).1 = w.q (i+1) := (w.flight i).symm
  have ho : ‖w.q (i+1) - o‖ = r := w.radial_norm _
  have e : tanS o (w.col i) + w.length i = -(r*p) := by
    rw [← tanS_flow0 hv,tanS,hx,real_inner_comm]
    have he := w.incoming_cosine i
    rw [Orbit.normal,real_inner_smul_right,← div_eq_inv_mul,div_eq_iff hr.ne'] at he
    change ⟪w.v i,w.radial (i+1)⟫ = -(r*p)
    rw [he,neg_mul,mul_comm]
  obtain ⟨hl,hL⟩ := length_bounds w i hc hf
  refine ⟨w.in_model hc.finiteHorizon i,b.1,b.2,?_,?_⟩
  · have hd : ‖(w.atSection i).1-w.q (i+1)‖ ≤ c.τmax := by
      rw [w.shifted hc.finiteHorizon,← hf,w.flight]
      change ‖w.q i + c.sf • w.v i - (w.q i + w.length i • w.v i)‖ ≤ _
      rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,w.v_unit,mul_one,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hl)]
      linarith [c.sf_pos]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add hd ho.le).trans (by unfold R; linarith))
  rw [w.shifted hc.finiteHorizon,← hf,tanH_flow0 hv,tanS_flow0 hv]
  change |tanH o r (w.col i)| ≤ _ ∧ -(c.τmax + r) ≤ tanS o (w.col i) + c.sf ∧
    tanS o (w.col i) + c.sf ≤ 0
  refine ⟨?_,by nlinarith [c.sf_pos],by nlinarith⟩
  have ht := line_sq hv o r (w.length i)
  rw [hx,ho,sub_neg_eq_add,add_comm (w.length i),e,neg_sq] at ht
  rw [show tanH o r (w.col i) = -(r*p)^2 by linarith,abs_neg,abs_of_nonneg (sq_nonneg _)]
  have hu' : p^2 * min 1 c.sf ≤ s := by
    rcases h with h|h
    · exact (mul_le_of_le_one_right (sq_nonneg p) (min_le_left _ _)).trans (by nlinarith)
    exact (mul_le_of_le_one_left (by have := c.sf_pos; positivity : 0 ≤ min 1 c.sf)
      (by nlinarith : p^2 ≤ 1)).trans ((min_le_right _ _).trans h)
  have hb : (c.κ⁻¹)^2 ≤ scale c * min 1 c.sf :=
    (div_le_iff₀ (lt_min one_pos c.sf_pos)).mp (le_max_right _ _)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hr.le hr' 2).trans hb)
    (sq_nonneg p)).trans ?_
  rw [mul_assoc,mul_comm (min _ _)]
  exact mul_le_mul_of_nonneg_left hu' (scale_pos c).le

/-- Failure of clearance at zero is detected on one of the
two prescribed shifted section states. -/
theorem detects (hT : T.FiniteHorizon) (hc : T.IsConst c) (hf : c.sf = Section.offset T)
    (hs : 0 < s) (hu : s < 1) (h : ¬w.Clearance s) :
    test hT c (scale c) s (project hT (w.atSection 0)) = 1 ∨
    test hT c (scale c) s (project hT (w.atSection (-1))) = 1 := by
  have go (j : ℤ) (hj : w.atSection j ∈ band T c (scale c*s)) :
      test hT c (scale c) s (project hT (w.atSection j)) = 1 :=
    (bounds (A := project hT '' band T c (scale c*s))
      (mul_pos (positive c).2 hs) _).2.1 ⟨_,hj,rfl⟩
  by_cases hb : c.sf ≤ s
  · exact Or.inl (go _ (next_ball w 0 hc hf (.inr hb)))
  by_cases hi : w.Far (-1) s
  · by_cases hj : w.Far 0 s
    · right
      apply go
      apply next_ball w _ hc hf
      left
      simp only [neg_add_cancel]
      rw [Orbit.cosine,Orbit.normal,real_inner_smul_right,← div_eq_inv_mul]
      exact lt_of_not_ge fun hn => h ⟨hu.le,hn,hi,hj⟩
    exact Or.inl (go _ (near_ball w 0 hc hf hs (le_of_not_ge hb) hu.le (le_max_left _ _) hj))
  exact Or.inr (go _ (near_ball w (-1) hc hf hs (le_of_not_ge hb) hu.le (le_max_left _ _) hi))

end Cutoff
end Flows.Billiards3D.Section
