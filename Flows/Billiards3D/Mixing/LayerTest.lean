import Flows.Billiards3D.Mixing.LayerVolume
import Flows.Framework.Plaques.FixedLayer

/-! # The boundary layer for a short signed orbit segment -/

open Billiard3D MeasureTheory Set Metric Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.FlightLayer
open Motion
variable {T : Table} (h : T.FiniteHorizon) {d : Phase T → ℝ}

/-- Nonnegative times.
On an interval shorter than the distance of either endpoint
from the scatterers the whole motion is a straight flight. -/
theorem forward (hd : ∀ x ∈ states T, d (project h x) = infDist x.1 T.scatterers)
    (p : Phase T) {t : ℝ} (ht : 0 ≤ t) :
    |d ((flow h).act t p) - d p| ≤ t ∧
      (t < d p ∨ t < d ((flow h).act t p) → dist p ((flow h).act t p) ≤ t) := by
  by_cases hp : p ∈ domain T
  · obtain ⟨x,hx,rfl⟩ : ∃ x ∈ T.Omega, project h x = p := ⟨lift p,hp,project_lift h p⟩
    have hf := physical (Table.flow_mem_Omega hx ht)
    rw [flow_eq h t hp,evolve_nonneg h (physical hx) ht,hd _ hf,hd _ (physical hx)]
    constructor
    · have h₁ := (lipschitz_infDist_pt T.scatterers).dist_le_mul (T.flow t x).1 x.1
      rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm (T.flow t x).1] at h₁
      exact h₁.trans (position h hx.2.1 ht)
    exact fun he => (quotient_bound (project_dist h) (physical hx) hf).trans (free h hx.2.1 ht he)
  simp [flow,hp,ht]

/-- Signed times.
For negative times start at the earlier endpoint and use the group law. -/
theorem signed (hd : ∀ x ∈ states T, d (project h x) = infDist x.1 T.scatterers)
    (p : Phase T) (t : ℝ) :
    |d ((flow h).act t p) - d p| ≤ |t| ∧
      (|t| < d p → dist ((flow h).act t p) p ≤ |t|) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht,dist_comm]
    exact ⟨(forward h hd p ht).1,fun hp => (forward h hd p ht).2 (Or.inl hp)⟩
  have hh := forward h hd ((flow h).act t p) (neg_nonneg.mpr ht)
  rw [← (flow h).add,neg_add_cancel,(flow h).zero] at hh
  rw [abs_of_nonpos ht,abs_sub_comm]
  exact ⟨hh.1,fun hp => hh.2 (Or.inr hp)⟩

/-- Linear boundary cutoff. -/
def cutoff (d : Phase T → ℝ) (δ : ℝ) (x : Phase T) := min (max ((3*δ-d x)/δ) 0) 1

/-- The cutoff takes values in the unit interval. -/
theorem cutoff_range (d : Phase T → ℝ) (δ : ℝ) (x : Phase T) :
    0 ≤ cutoff d δ x ∧ cutoff d δ x ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

/-- Lipschitz estimate at the width of the layer. -/
theorem cutoff_lip (hl : LipschitzWith 1 d) {δ B : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1) (hb : 1 ≤ B) :
    HolderControl (cutoff d δ) 1 (B/δ) := by
  have hp := zero_lt_one.trans_le hb
  refine ⟨by positivity,fun x => ?_,fun x y => ?_⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (cutoff_range d δ x).1]
    exact (cutoff_range d δ x).2.trans ((one_le_div hd).mpr (hd'.trans hb))
  rw [Real.norm_eq_abs,Real.rpow_one,div_mul_eq_mul_div]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp; positivity))
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos hd,abs_sub_comm]
  have he := hl.dist_le_mul x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at he
  exact div_le_div_of_nonneg_right (he.trans (le_mul_of_one_le_left dist_nonneg hb)) hd.le

/-- Volume of the cutoff.
The same distance and constant apply at every width up to one. -/
theorem cutoff_mass :
    ∃ (d : Phase T → ℝ) (B : ℝ), LipschitzWith 1 d ∧
      (∀ x ∈ states T, d (project h x) = infDist x.1 T.scatterers) ∧ 1 ≤ B ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (∫ x, cutoff d δ x ∂vol h) ≤ B*δ := by
  obtain ⟨d,hl,he⟩ := quotient_distance h (π := project h) (project_dist h) (project_image h)
  obtain ⟨C,hC,hv⟩ := Spheres.projected_layer h (project_meas h) hl.continuous.measurable
    ((full_states T).mono he)
  have : IsFiniteMeasure (vol h) := ⟨by rw [vol_unit]; exact ENNReal.one_lt_top⟩
  let B := max 1 (3*C)
  have hb : 1 ≤ B := le_max_left _ _
  refine ⟨d,B,hl,he,hb,fun δ hd hd' => ?_⟩
  have hh := cutoff_lip hl hd hd' hb
  have hm := measurableSet_le hl.continuous.measurable (measurable_const (a := 3*δ))
  refine le_trans ?_ ((hv (3*δ) (by positivity) (by linarith only [hd'])).trans ?_)
  · rw [← integral_indicator_one hm]
    apply integral_mono (hh.integrable zero_lt_one) ((integrable_const (1:ℝ)).indicator hm)
    intro x
    by_cases hx : d x ≤ 3*δ
    · rw [indicator_of_mem hx]
      exact (cutoff_range _ _ _).2
    rw [indicator_of_notMem hx]
    exact (min_le_left _ _).trans (max_le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hx)) hd.le) le_rfl)
  rw [← mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le

/-- A uniform layer test for every phase point. -/
theorem fixed_layer : ∃ B : ℝ, FixedLayer (flow h) (vol h) B := by
  obtain ⟨d,B,hl,he,hb,hm⟩ := cutoff_mass h
  refine ⟨B,zero_lt_one.trans_le hb,fun δ hd hd' => ?_⟩
  have hh := cutoff_lip hl hd hd' hb
  refine ⟨cutoff d δ,hh,fun x => (cutoff_range _ _ x).1,hm δ hd hd',fun p => ?_⟩
  rcases le_or_gt (d p) δ with hp|hp
  · left
    intro s hs
    have hu := (abs_le.mp (signed h he p s).1).2
    exact min_eq_right ((one_le_div hd).mpr (by linarith only [hu,hs,hp]) |>.trans (le_max_left _ _))
  exact Or.inr fun s hs => ((signed h he p s).2 (hs.trans_lt hp)).trans
    (hs.trans (le_mul_of_one_le_left hd.le hb))

end Flows.Billiards3D.FlightLayer
