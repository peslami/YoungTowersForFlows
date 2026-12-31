module

public import Flows.Framework.Replacement.ArrivalDensity
public import Flows.Framework.Cancellation.PastSquare

/-! # Size and variation before averaging in the past -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Topology
open NaturalExtension
variable {v : X → ℝ → ℝ} {g : M → ℝ} {L : ℝ}
variable {B γ D : ℝ}
variable {χ : ℝ → ℝ} {K : ℝ}
variable {A c R : ℝ} {U W : X × (ℕ → ι) → ℝ → ℝ}

/-- Regularity at a fixed past.
One constant bounds size and the combined variation in height
and future. The two heights are at most one unit apart. -/
structure SliceBounds (U : X × (ℕ → ι) → ℝ → ℝ) (γ A : ℝ) : Prop where
  size : ∀ p s, |U p s| ≤ A
  change : ∀ x z y s t, |s-t| ≤ 1 →
    |U (x,y) s - U (z,y) t| ≤ A * (|s-t| + dist x z ^ γ)

omit [MeasurableSpace X] [MeasurableSpace ι] in
/-- Products at a fixed past.
Change one factor at a time. -/
theorem SliceBounds.mul (hu : SliceBounds U γ A) (hw : SliceBounds W γ B) :
    SliceBounds (fun p s => U p s * W p s) γ (2*A*B) := by
  constructor
  · intro p s
    rw [abs_mul]
    have ha := (abs_nonneg _).trans (hu.size p s)
    exact mul_le_mul ((hu.size p s).trans (by linarith)) (hw.size p s)
      (abs_nonneg _) (by positivity)
  intro x z y s t ht
  refine (abs_sub_le _ (U (x,y) s * W (z,y) t) _).trans ?_
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (hu.size (x,y) s) (hw.change x z y s t ht) (abs_nonneg _)
    ((abs_nonneg _).trans (hu.size (x,y) s))) (mul_le_mul (hu.change x z y s t ht)
      (hw.size (z,y) t) (abs_nonneg _) ((abs_nonneg _).trans (hu.change x z y s t ht)))).trans_eq
    (by ring)

/-- Regularity of the conditional density.
Use a common constant for its upper bound and Hölder variation. -/
theorem density_slices :
    ∃ A : ℝ, 0 < A ∧ ∀ γ : ℝ, 0 < γ → γ ≤ T.ζ →
      SliceBounds (fun p _ => V.E.H p.1 p.2) γ A := by
  obtain ⟨a,ha,hh⟩ := V.E.bounds
  obtain ⟨d,hd,h⟩ := V.E.holder
  refine ⟨a+d,by positivity,fun γ hg hz => ⟨?_,?_⟩⟩
  · intro p s
    have hp := hh p.1 p.2
    rw [abs_of_nonneg ((inv_nonneg.mpr ha.le).trans hp.1)]
    exact hp.2.trans (le_add_of_nonneg_right hd)
  intro x z y s t _
  refine (h x z y).trans (mul_le_mul (le_add_of_nonneg_left ha.le) ?_
    (Real.rpow_nonneg dist_nonneg _) (by positivity))
  exact (Real.rpow_le_rpow_of_exponent_ge_of_imp dist_nonneg (T.distortion.diameter x z)
    hz (fun _ he => absurd he T.distortion.exponent.ne')).trans (le_add_of_nonneg_left (abs_nonneg _))

/-- Cutoff at stable heights.
The variation of the shift controls the extra change in height. -/
theorem cutoff_slices (hk : Smoothing χ K) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    SliceBounds (fun p s => V.cutoff χ p.2 (V.unstableHeight (p,s))) γ (1+2*K*T.C) := by
  have hK := (hk.nonneg 0).trans (hk.size 0)
  have hc := T.constant
  have hc' : 0 < T.C := by linarith
  constructor
  · intro p s
    have hp := V.cutoff_range hk p.2 (V.unstableHeight (p,s))
    rw [abs_of_nonneg hp.1]
    exact hp.2.trans (le_add_of_nonneg_right (by positivity))
  intro x z y s t _
  refine (V.cutoff_lip hk y _ _).trans ?_
  simp only [unstableHeight,add_sub_add_comm s]
  have he := (abs_add_le (s-t) _).trans (add_le_add le_rfl (shift_holder hg hz x z (V.π y)))
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*K)).trans ?_
  calc
    _ ≤ 2*K * (T.C * (|s-t| + dist x z ^ γ)) := by
      rw [mul_add T.C]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (le_mul_of_one_le_left (abs_nonneg _) hc) le_rfl) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le) (by positivity)

/-- Arrival bounds independent of the delay.
Choose the count before the support-restricted input and
absorb the cutoff variation into the common constant. -/
theorem arrival_slices (hk : Smoothing χ K) (L : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (v : X → ℝ → ℝ) (γ B : ℝ),
      (∀ x t, v x t ≠ 0 → |t| ≤ L) → PointwiseRegular v γ B →
      0 ≤ B → 0 < γ → γ ≤ T.ζ → ∀ D : ℝ, SliceBounds (V.arrival χ v D) γ (A*B) := by
  obtain ⟨N,hN,hn⟩ := delayed_regular T L
  have hK := (hk.nonneg 0).trans (hk.size 0)
  have hC : 0 < T.C := zero_lt_one.trans_le T.constant
  refine ⟨2*(1+2*K*T.C)*(N*(2*T.C+1)),by positivity,?_⟩
  intro v γ B hs hv hb hg hz D
  obtain ⟨h₁,h₂⟩ := hn v γ B hs hv hb hg hz D
  rw [mul_assoc (2*(1+2*K*T.C))]
  apply (V.cutoff_slices hk hg hz).mul
  constructor
  · intro p s
    exact (h₁ p s).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (by linarith)) hb)
  intro x z y s t ht
  refine (h₂ x z y s t ht).trans ?_
  rw [show (N:ℝ)*(2*T.C+1)*B*(|s-t| + dist x z ^ γ) =
    N * (B * ((2*T.C+1)*|s-t| + (2*T.C+1)*dist x z ^ γ)) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith)) le_rfl) hb) (by positivity)

end
end Flows.Framework.YoungStructure.Realization
