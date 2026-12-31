module

public import Flows.Framework.Cancellation.ShortFiber
public import Flows.Framework.Cancellation.PastSquare

/-! # Weighted variation at a fixed integration past -/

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
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
variable {r A : ℝ}

/-- Uniform density constants.
Decrease the exponent using the diameter bound. -/
theorem short_density (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ L A : ℝ, 0 < L ∧ 0 ≤ A ∧ (∀ x y, |V.E.H x y| ≤ L) ∧
      ∀ x z y, |V.E.H x y - V.E.H z y| ≤ A * dist x z ^ γ := by
  obtain ⟨L,hL,hl⟩ := V.E.bounds
  obtain ⟨A,hA,ha⟩ := V.E.holder
  refine ⟨L,A,hL,hA,fun x y => ?_,fun x z y => (ha x z y).trans ?_⟩
  · rw [abs_of_pos ((inv_pos.mpr hL).trans_le (hl x y).1)]
    exact (hl x y).2
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge_of_imp dist_nonneg (T.distortion.diameter x z)
      hz (fun _ h => by linarith)) hA

/-- Change in the density and the entry.
Use the common height bound at the second future and the
variation estimate at the same integration past. -/
theorem shortFiber_gap (hv : EntryEstimates T v γ C r)
    (hc : 0 ≤ C) (hr : 0 < r) (hr' : r ≤ 1) (hg : 0 < γ) (hz : γ ≤ T.ζ)
    (hl : ∀ x y, |V.E.H x y| ≤ L)
    (hd : ∀ x z y, |V.E.H x y - V.E.H z y| ≤ A * dist x z ^ γ)
    (n : ℕ) (p : ℕ → ι) (x z : X) (y : ℕ → ι) :
    HeightBound (fun s => V.shortFiber v n p x y s - V.shortFiber v n p z y s)
      (2*(L+A)*(2*(1+3*T.C)*(C/r))*dist x z ^ γ) := by
  let F := fun u s => v ((backward T.B)^[n] (u,y)).1 (s - V.shortOrigin n p u y)
  have hm (u) : Measurable (F u) :=
    (hv.regular.1 _).continuous.measurable.comp (measurable_id.sub measurable_const)
  have ht : C ≤ 2*(1+3*T.C)*(C/r) :=
    (le_div_self hc hr hr').trans (le_mul_of_one_le_left (by positivity) (by linarith [T.constant]))
  have hb : HeightBound (F z) (2*(1+3*T.C)*(C/r)) :=
    ((hv.height _).mono ht).translated (a := V.shortOrigin n p z y)
      (Eventually.of_forall fun _ => rfl)
  exact weighted_difference (hm x) (hm z) (V.short_origin_variation hv hc hr hg hz n p x z y)
    hb (hl x y) (hd x z y) le_rfl

/-- Common support interval.
Use the preceding time at the first future for both profiles.
The two changes of clock cost only a bounded enlargement. -/
theorem shortFiber_support (hv : EntryEstimates T v γ C r)
    (hR : ∀ x y, |T.B.shift x y| ≤ R)
    (n : ℕ) (p : ℕ → ι) (x z : X) (y : ℕ → ι) (s : ℝ)
    (hs : C+R+2*T.C+preceding (T := T) n (x,y) < |s|) :
    V.shortFiber v n p z y s = 0 := by
  have hg := T.distortion.exponent
  have he := preceding_holder (T := T) hg le_rfl n z x y
  have hu := Real.rpow_le_one (dist_nonneg (x := z) (y := x)) (T.distortion.diameter z x) hg.le
  have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*T.C by linarith [T.constant])
  have hd := abs_sub (T.B.shift z (V.π p)) (preceding (T := T) n (z,y))
  rw [abs_of_nonneg (preceding_nonneg n (z,y))] at hd
  have hb := abs_add_le (s - V.shortOrigin n p z y) (V.shortOrigin n p z y)
  rw [sub_add_cancel] at hb
  unfold shortFiber
  rw [hv.support _ _ (by unfold shortOrigin at *; linarith [(abs_le.mp he).2,hR z (V.π p)]),
    mul_zero]

/-- Weighted difference on the common past space.
Only the exponential of the preceding time depends on the
integration past in the majorant. -/
theorem shortFiber_weight (hc : 0 ≤ C) (ha : 0 ≤ a) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {r : ℝ} {v : X → ℝ → ℝ}, EntryEstimates T v γ C r →
      0 < r → r ≤ 1 → ∀ (n : ℕ) (p : ℕ → ι) (x z : X) (y : ℕ → ι),
      WeightedHeight (fun s => V.shortFiber v n p x y s - V.shortFiber v n p z y s) a 0
        (Real.exp (a * preceding (T := T) n (x,y)) * (K/r*dist x z ^ γ)) := by
  obtain ⟨L,A,hL,hA,hl,hd⟩ := V.short_density hg hz
  obtain ⟨R,hR⟩ := T.bounded
  have hC := zero_le_one.trans T.constant
  let K := Real.exp (a*(C+R+2*T.C)) * (2*(L+A)*(2*(1+3*T.C)*C))
  refine ⟨K,by unfold K; positivity,?_⟩
  intro r v hv hr hr' n p x z y
  have hm (u) : Measurable (V.shortFiber v n p u y) :=
    (V.measurable_shortFiber hv.measurable n p u).comp (measurable_const.prodMk measurable_id)
  have hs (s : ℝ) (h : C+R+2*T.C+preceding (T := T) n (x,y) < |s|) :
      V.shortFiber v n p x y s - V.shortFiber v n p z y s = 0 := by
    rw [V.shortFiber_support hv hR n p x x y s h,V.shortFiber_support hv hR n p x z y s h,
      sub_zero]
  have hu := weighted_of_support ((hm x).sub (hm z))
    (V.shortFiber_gap hv hc hr hr' hg hz hl hd n p x z y) hs ha
  unfold K
  rw [mul_add a,Real.exp_add] at hu
  convert hu using 1
  ring

end
end Flows.Framework.YoungStructure.Realization
