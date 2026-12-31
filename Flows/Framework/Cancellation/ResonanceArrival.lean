module

public import Flows.Framework.Cancellation.ResonanceShift

/-! # The effect of a displacement on half the destinations

A common arrival time disappears after translating the height
integral. The absolute change of the norm is therefore constant
on the displaced half and zero elsewhere. -/

@[expose] public section
open MeasureTheory Real Set Function
open scoped ENNReal
noncomputable section
namespace Flows.Framework.Resonance
variable {r c Q : ℝ} {j : ℕ}

/-- Sum of two arrivals.
Both pieces have weight w. At height s the first piece
arrives with time t and the second with time t+d. -/
def arrivals (h : ℝ → ℝ) (w t d : ℝ) (s : ℝ) :=
  w*h (s+t) + w*h (s+(t+d))

/-- Common time invariance.
Subtract the common time by changing the variable in height. -/
theorem arrivals_origin (h : ℝ → ℝ) (w t d : ℝ) :
    heightSize (arrivals h w t d) = heightSize (arrivals h w 0 d) := by
  unfold heightSize
  rw [← integral_add_right_eq_self (fun s => arrivals h w 0 d s ^ 2) t]
  simp only [arrivals,add_zero,zero_add,add_assoc]

/-- Height norm difference.
Apply the reverse triangle inequality in the square integral space. -/
theorem height_difference {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |heightSize f - heightSize g| ≤ heightSize (f-g) := by
  rw [heightSize_eq hf,heightSize_eq hg,heightSize_eq (hf.sub hg),MemLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

/-- Relative time change.
Only the second piece moves. Changing variables in its
squared difference reverses the sign of the translation. -/
theorem arrivals_difference {h : ℝ → ℝ} (hh : MemLp h 2 volume) (w d : ℝ) :
    |heightSize (arrivals h w 0 d) - heightSize (arrivals h w 0 0)| ≤
      |w| * heightSize (fun s => h (s-d) - h s) := by
  have hi (b : ℝ) : MemLp (arrivals h w 0 b) 2 volume := by
    unfold arrivals
    simp only [add_zero,zero_add]
    exact (hh.const_mul w).add ((hh.comp_measurePreserving
      (measurePreserving_add_right volume b)).const_mul w)
  refine (height_difference (hi d) (hi 0)).trans_eq ?_
  unfold heightSize
  rw [← integral_sub_right_eq_self (fun s => (arrivals h w 0 d - arrivals h w 0 0) s ^ 2) d]
  simp only [Pi.sub_apply,arrivals,add_zero,zero_add,sub_add_cancel,add_sub_add_left_eq_sub,
    ← mul_sub,mul_pow,integral_const_mul,Real.sqrt_mul (sq_nonneg w),Real.sqrt_sq_eq_abs]
  congr 2
  exact integral_congr_ae (ae_of_all _ fun _ => sub_sq_comm _ _)

/-- Two arrival times.
The norm change vanishes outside the set carrying
the relative delay. The identity also gives integrability. -/
theorem two_times {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hμ : μ univ = 1) {A : Set X} (ha : MeasurableSet A)
    (h : ℝ → ℝ) (w d : ℝ) (t : X → ℝ) :
    let δ := A.indicator (fun _ => d)
    let F := fun x => |heightSize (arrivals h w (t x) (δ x)) -
      heightSize (arrivals h w (t x) 0)|
    Integrable F μ ∧ (∫ x, F x ∂μ) =
      μ.real A * |heightSize (arrivals h w 0 d) - heightSize (arrivals h w 0 0)| := by
  intro δ F
  let K := |heightSize (arrivals h w 0 d) - heightSize (arrivals h w 0 0)|
  let _ : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have he : F = A.indicator (fun _ => K) := by
    funext x
    unfold F δ
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx,indicator_of_mem hx,arrivals_origin,arrivals_origin h w (t x) 0]
    rw [indicator_of_notMem hx,indicator_of_notMem hx,sub_self,abs_zero]
  rw [he]
  refine ⟨(integrable_const _).indicator ha,?_⟩
  rw [integral_indicator ha,setIntegral_const,smul_eq_mul]

/-- Displacement on half of the destinations.
A full period on a set of measure one half changes the
integrated arrival norms by at most a constant times the
square root of the width. -/
theorem half_arrival_error {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hμ : μ univ = 1) {A : Set X} (ha : MeasurableSet A) (hA : μ.real A = 1/2)
    (hj : j ≠ 0) (hc : 0 < c) (Q w : ℝ) (t : X → ℝ) :
    let h := resonantOutput Q j c
    let δ := A.indicator (fun _ => 2*dyadicWidth Q j)
    (∫ x, |heightSize (arrivals h w (t x) (δ x)) -
      heightSize (arrivals h w (t x) 0)| ∂μ) ≤ 8 * |w| * c * sqrt (dyadicWidth Q j) := by
  intro h δ
  rw [(two_times hμ ha h w (2*dyadicWidth Q j) t).2,hA]
  refine (mul_le_mul_of_nonneg_left ((arrivals_difference (output_integrable hc Q j) w _).trans
    (mul_le_mul_of_nonneg_left (period_error hj hc Q) (abs_nonneg _))) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  ring

/-- Norm change at a single destination.
The estimate holds at every destination, independently of
the initial common time. -/
theorem arrival_error (hj : j ≠ 0) (hc : 0 < c) (Q w t : ℝ) {d : ℝ}
    (hd : d = 0 ∨ d = 2*dyadicWidth Q j) :
    let h := resonantOutput Q j c
    |heightSize (arrivals h w t d) - heightSize (arrivals h w t 0)| ≤
      |w| * (16*c*sqrt (dyadicWidth Q j)) := by
  intro h
  rcases hd with rfl | rfl
  · rw [sub_self,abs_zero]
    have hr : 0 < dyadicWidth Q j := by unfold dyadicWidth; positivity
    positivity
  rw [arrivals_origin,arrivals_origin h w t 0]
  exact (arrivals_difference (output_integrable hc Q j) w _).trans
    (mul_le_mul_of_nonneg_left (period_error hj hc Q) (abs_nonneg _))

/-- For Remark 6.8. Resonance at a single scale.
On any prescribed plaque choose a unit amplitude at the
given positive index. The output stays uniformly large for
small widths. Moving one of two equal pieces by a full
period on half the destinations has a vanishing cost. -/
theorem one_scale (X : Type*) [MetricSpace X] [MeasurableSpace X] {Y : Type*} (y : Y)
    (hj : 1 ≤ j) (hc : 0 < c) (hc' : c ≤ 1) (Q : ℝ) :
    let r := dyadicWidth Q j
    ∃ u : Profile X Y, u.past = y ∧ (∀ γ, u.Amplitude γ 1) ∧ ∀ x,
      u.value x = truncated r c ∧
      let h := (u.output Q j).value x
      (∀ s, |s| + 2*r ≤ 1/2 → h s = 8*c/π^2 * oscillation r s) ∧
      (16*r ≤ 1 → 0 < 4*c/π^2 ∧ 4*c/π^2 ≤ heightSize h) ∧
      heightSize (fun s => h (s-2*r) - h s) ≤ 16*c*sqrt r ∧
      ∀ {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}, μ univ = 1 →
        ∀ A : Set Z, MeasurableSet A → μ.real A = 1/2 → ∀ (w : ℝ) (t : Z → ℝ),
          let δ := A.indicator (fun _ => 2*r)
          (∫ z, |heightSize (arrivals h w (t z) (δ z)) -
            heightSize (arrivals h w (t z) 0)| ∂μ) ≤ 8 * |w| * c * sqrt r := by
  intro r
  obtain ⟨u,hy,hu,ha⟩ := truncated_profile X y r hc hc'
  refine ⟨u,hy,ha,fun x => ⟨hu x,?_⟩⟩
  intro h
  have he : h = resonantOutput Q j c := by
    funext s
    unfold h
    rw [Profile.output_eq,hu x]
    rfl
  rw [he]
  have hj' : j ≠ 0 := by omega
  exact ⟨fun _ hs => output_inside Q hj' c hs,output_lower hj' hc,period_error hj' hc Q,
    fun hμ _ hm hA w t => half_arrival_error hμ hm hA hj' hc Q w t⟩

end Flows.Framework.Resonance
