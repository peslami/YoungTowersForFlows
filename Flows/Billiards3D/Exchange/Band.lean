import Flows.Billiards3D.Exchange.Cutoff
import Flows.Billiards3D.Exchange.Constants

/-! # Band -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}

open Motion
namespace Cutoff

local notation "X" => E3 × E3
variable {c : TableConst} {x y : X} {s A : ℝ}

/-- The radius, transition width and enlarged slab coefficient. -/
def R (c : TableConst) := c.τmax + c.κ⁻¹ + 2
/-- Width. -/
def width (c : TableConst) := min 1 (c.sf / (2 * (1 + R c)))
/-- D. -/
def D (c : TableConst) (A : ℝ) := A + (4 * R c + 2 * R c ^ 2)

/-- The narrower set of lines that trigger the cutoff. -/
def band (T : Table) (c : TableConst) (a : ℝ) : Set X :=
  {x | x ∈ physical T ∧ ∃ (i : Fin T.k) (v : Fin 3 → ℤ),
    ‖x.1 - T.ctr i v‖ ≤ R c - 1 ∧ |tanH (T.ctr i v) (T.radius i) x| ≤ a ∧
    -(c.τmax + T.radius i) ≤ tanS (T.ctr i v) x ∧ tanS (T.ctr i v) x ≤ 0}

/-- Test. -/
def test (hT : T.FiniteHorizon) (c : TableConst) (A s : ℝ) :=
  ramp (project hT '' band T c (A*s)) (width c * s)

/-- Positive. -/
theorem positive (c : TableConst) : 0 < R c ∧ 0 < width c := by
  have := c.τmax_pos
  have := c.κ_pos
  have := c.sf_pos
  unfold width R
  constructor <;> positivity

/-- The cutoff respects lattice translations. -/
theorem shift (h : y ∈ band T c A) (v : Fin 3 → ℤ) : tshift v y ∈ band T c A := by
  obtain ⟨hy,i,w,he⟩ := h
  refine ⟨physical_shift.mpr hy,i,w+v,?_⟩
  simp only [tanH,tanPerp,tanS,tshift,tshift_sub_ctr] at he ⊢
  exact he

/-- Norm one. -/
theorem norm_one (hx : x ∈ physical T) : ‖x.2‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using hx.2

/-- Every nonzero value lies in the tangency slab.
The last radius bound also controls the number of relevant translates. -/
theorem support (hT : T.FiniteHorizon) (hx : x ∈ physical T) (hs : 0 < s) (hu : s ≤ 1)
    (ht : test hT c A s (project hT x) ≠ 0) :
    ∃ (i : Fin T.k) (v : Fin 3 → ℤ),
      ‖x.1 - T.ctr i v‖ ≤ R c ∧ |tanH (T.ctr i v) (T.radius i) x| ≤ D c A * s ∧
      -(c.τmax + T.radius i + 2*c.sf) ≤ tanS (T.ctr i v) x ∧ tanS (T.ctr i v) x ≤ c.sf / 2 := by
  obtain ⟨hr,hw⟩ := positive c
  obtain ⟨_,⟨y,hy,rfl⟩,hd⟩ := (bounds (A := project hT '' band T c (A*s))
    (mul_pos hw hs) (project hT x)).2.2 ht
  obtain ⟨v,hv⟩ := near hT hx hy.1 hd
  obtain ⟨hy',i,z,hb,he,hl,hh⟩ := shift hy v
  let b := T.ctr i z
  let u := tshift v y
  have ht' : dist x u ≤ width c := hv.le.trans (mul_le_of_le_one_right hw.le hu)
  have hw' : width c ≤ 1 := min_le_left _ _
  have hd' : dist x u ≤ s := hv.le.trans (mul_le_of_le_one_left hs.le hw')
  have hq : ‖x.1-u.1‖ ≤ dist x u := by rw [← dist_eq_norm,Prod.dist_eq]; exact le_max_left _ _
  have hp : ‖x.2-u.2‖ ≤ dist x u := by rw [← dist_eq_norm,Prod.dist_eq]; exact le_max_right _ _
  have hb' : ‖x.1-b‖ ≤ R c := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ u.1 _).trans
      ((add_le_add (hq.trans (ht'.trans hw')) hb).trans (by linarith))
  have h1 := norm_one hx
  have h2 := norm_one hy'
  have hj : ‖u.1-b‖ ≤ R c := hb.trans (sub_le_self _ zero_le_one)
  refine ⟨i,z,hb',?_,?_⟩
  · have hdif := abs_tanH_sub_le' (ρ := T.radius i) h1 h2 hb' hj (hq.trans hd') (hp.trans hd')
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hdif)).trans ((add_le_add le_rfl he).trans (by unfold D; linarith))
  · have e : tanS b x - tanS b u =
        ⟪x.1-u.1,x.2⟫ + ⟪u.1-b,x.2-u.2⟫ := by
      simp only [tanS,inner_sub_left,inner_sub_right]
      ring
    have e' : |tanS b x - tanS b u| ≤ c.sf / 2 := by
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
        (abs_real_inner_le_norm _ _)).trans ?_)
      rw [h1,mul_one]
      refine (add_le_add (hq.trans ht') (mul_le_mul hj (hp.trans ht') (norm_nonneg _) hr.le)).trans ?_
      have h : width c ≤ c.sf / (2 * (1 + R c)) := min_le_right _ _
      linarith [(le_div_iff₀ (by positivity : 0 < 2*(1+R c))).mp h]
    obtain ⟨ha,hb⟩ := abs_le.mp e'
    change -(c.τmax + T.radius i) ≤ tanS b u at hl
    change tanS b u ≤ 0 at hh
    change -(c.τmax + T.radius i + 2*c.sf) ≤ tanS b x ∧ tanS b x ≤ c.sf / 2
    constructor <;> linarith [c.sf_pos]

end Cutoff
end Flows.Billiards3D.Section
