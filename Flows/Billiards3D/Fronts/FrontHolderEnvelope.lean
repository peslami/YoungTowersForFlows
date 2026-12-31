import Flows.Billiards3D.Fronts.FrontHolderCutoff

/-! # Hölder approximation away from the collision layer -/

open Billiard3D MeasureTheory Set Filter Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion FlightLayer
variable {T : Table} {h : T.FiniteHorizon} {d g : Phase T → ℝ} {δ α L : ℝ}

/-- Trimmed Lipschitz envelope.
The approximation error separates into a uniform term and the cutoff.
The time bound uses only the motion outside the collision layer. -/
theorem trim (hl : LipschitzWith 1 d)
    (he : ∀ x ∈ states T, d (project h x) = infDist x.1 T.scatterers)
    (hd : 0 < δ) (hs : δ ≤ 1) (ha : 0 < α) (ha' : α ≤ 1)
    (hg : HolderControl g α 1) :
    ∃ k : Phase T → ℝ, FlowTest (flow h) (2/δ) k ∧
      ∀ x, |g x - k x| ≤ δ^α + cutoff d δ x := by
  let f := envelope g (1*δ^(α-1))
  let q := cutoff d δ
  obtain ⟨hf,hg'⟩ := hg.approximate ha ha' hd hs
  have hb (x) : |f x| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := hg.envelope_bounds (L := 1*δ^(α-1)) (by positivity) x
    refine abs_le.mpr ⟨h₁,?_⟩
    exact (by simpa [f] using h₂ x : f x ≤ g x).trans
      (abs_le.mp (by simpa using hg.bound x)).2
  have hq := cutoff_test hl he hd hs
  have hc (x) : |1-q x| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := cutoff_range d δ x
    unfold q
    exact abs_le.mpr (by constructor <;> linarith)
  refine ⟨fun x => (1-q x)*f x,off_layer_test he hd hs ?_ ?_ ?_,?_⟩
  · intro x
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc x)).trans (hb x)
  · intro x y
    have h₁ : |f x - f y| ≤ 1/δ * dist x y := by
      have hi := hf.variation x y
      rw [Real.norm_eq_abs,rpow_one] at hi
      have hL : 1*δ^(α-1) ≤ 1/δ := by
        rw [one_mul,rpow_sub_one hd.ne']
        exact div_le_div_of_nonneg_right (rpow_le_one hd.le hs ha.le) hd.le
      exact hi.trans (mul_le_mul_of_nonneg_right hL dist_nonneg)
    rw [show (1-q x)*f x - (1-q y)*f y = (1-q x)*(f x-f y)+(q y-q x)*f y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (hc x) h₁ (abs_nonneg _) zero_le_one)
      (mul_le_mul ((abs_sub_comm _ _).le.trans (hq.space x y)) (hb y) (abs_nonneg _)
        (by positivity))).trans_eq (by ring)
  · intro x hx
    rw [show q x = 1 from cutoff_one hd hx,sub_self,zero_mul]
  intro x
  rw [show g x - (1-q x)*f x = g x - f x + q x*f x by ring]
  refine (abs_add_le _ _).trans (add_le_add (by simpa [f] using hg' x) ?_)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ q x from (cutoff_range _ _ _).1)]
  exact mul_le_of_le_one_right (cutoff_range _ _ _).1 (hb x)

end Flows.Billiards3D.Front
