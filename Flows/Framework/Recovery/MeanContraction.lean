module

public import Flows.Framework.Recovery.PlaqueMean
public import ErgodicTheory.NaturalExtension.RelativeScale

/-! # Convergence of transported profiles to their plaque means -/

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
variable {γ : ℝ}

/-- Common inverse itinerary.
Two futures at the same past retain identical past coordinates
and approach each other by the inverse contraction factor. -/
theorem common_inverse (T : YoungStructure ψ X Y ι) (n : ℕ) (x z : X) (y : ℕ → ι) :
    let p := (backward T.B)^[n] (x,y)
    let q := (backward T.B)^[n] (z,y)
    p.2 = q.2 ∧ dist p.1 q.1 ≤ T.lam^n := by
  induction n with
  | zero => exact ⟨rfl,by simpa using T.distortion.diameter x z⟩
  | succ n ih =>
    simp only [iterate_succ_apply',backward,ih.1,pow_succ']
    exact ⟨trivial,(T.distortion.contracts _ _ _).trans
      (mul_le_mul_of_nonneg_left ih.2 T.distortion.factor.le)⟩

/-- Transport of the weight.
The elapsed sum is the displacement in the weighted norm. -/
theorem transported_weight (hw : ∀ x y, WeightedHeight (U (x,y)) a 0 K)
    (n : ℕ) (x : X) (y : ℕ → ι) :
    WeightedHeight (V.transported U n (x,y)) a (elapsed tail V.previousTime n y) K := by
  let p := (backward T.B)^[n] (x,y)
  have ht := (hw p.1 p.2).translate (elapsed tail V.previousTime n y)
  rw [add_zero] at ht
  exact ht

/-- Geometric error of the plaque means.
Translate the Hölder estimate at the common inverse past and
average the resulting error over the second future coordinate. -/
theorem transported_error (ha : 0 < a) (hγ : 0 < γ) (hL : 0 ≤ L)
    (hm : Measurable (uncurry U)) (hw : ∀ x y, WeightedHeight (U (x,y)) a 0 K)
    (he : ∀ x z y, WeightedHeight (fun s => U (x,y) s - U (z,y) s) a 0 (L*dist x z ^ γ))
    (n : ℕ) (x : X) (y : ℕ → ι) :
    WeightedHeight (fun s => V.transported U n (x,y) s -
      V.plaqueMean (V.transported U n) y s) a (elapsed tail V.previousTime n y)
      (L*(T.lam ^ γ)^n) := by
  refine V.mean_error ha (V.measurable_transport hm n) y
    (fun z => V.transported_weight hw n z y) x (fun z => ?_)
  let p := (backward T.B)^[n] (x,y)
  let q := (backward T.B)^[n] (z,y)
  have h := common_inverse T n x z y
  have hle : L*dist p.1 q.1 ^ γ ≤ L*(T.lam ^ γ)^n := by
    rw [← Real.rpow_mul_natCast T.distortion.factor.le,mul_comm γ,
      Real.rpow_natCast_mul T.distortion.factor.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg h.2 hγ.le) hL
  have ht := (he p.1 q.1 p.2).translate (elapsed tail V.previousTime n y)
  rw [add_zero] at ht
  change WeightedHeight (fun s => U (p.1,p.2) (s+elapsed tail V.previousTime n y) -
    U (q.1,q.2) (s+elapsed tail V.previousTime n y)) _ _ _
  rw [show q.2 = p.2 from h.1.symm]
  exact HeightBound.mono ht hle

/-- Integrability of transported means.
The same weighted bound works at every return count, despite
the dependence of the displacement on the past. -/
theorem transported_mean_integrable (ha : 0 < a) (hm : Measurable (uncurry U))
    (hw : ∀ x y, WeightedHeight (U (x,y)) a 0 K) (n : ℕ) :
    Integrable (uncurry (V.plaqueMean (V.transported U n))) (V.E.m.snd.prod volume) := by
  obtain ⟨_,_,hc⟩ := WeightedHeight.family ha
  have hn := V.measurable_transport hm n
  exact (hc V.E.mass _ (elapsed tail V.previousTime n) K (V.measurable_mean hn)
    (Eventually.of_forall fun y => V.mean_weight hn y
      (fun x => V.transported_weight hw n x y))).1

/-- Convergence against bounded measurable observables.
The inverse contraction factor raised to the Hölder exponent
is strictly below one. Apply the uniform observation estimate. -/
theorem transported_mean_limit (ha : 0 < a) (hγ : 0 < γ) (hL : 0 ≤ L)
    (hm : Measurable (uncurry U)) (hw : ∀ x y, WeightedHeight (U (x,y)) a 0 K)
    (he : ∀ x z y, WeightedHeight (fun s => U (x,y) s - U (z,y) s) a 0 (L*dist x z ^ γ))
    (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ R) :
    Tendsto (fun n => V.pastObservation (V.plaqueMean (V.transported U n)) t g)
      atTop (𝓝 (V.jointObservation U t g)) := by
  obtain ⟨_,_,hc⟩ := WeightedHeight.family ha
  have hμ : V.E.m univ = 1 := by rw [← Measure.snd_univ,V.E.mass]
  have hi := (hc hμ U (fun _ => 0) K hm (Eventually.of_forall fun p => hw p.1 p.2)).1
  refine V.mean_limit (B := fun n => L*(T.lam ^ γ)^n) ha hm hi
    (fun n => V.measurable_mean (V.measurable_transport hm n))
    (V.transported_mean_integrable ha hm hw)
    (fun n => Eventually.of_forall fun p => V.transported_error ha hγ hL hm hw he n p.1 p.2)
    ?_ t hg hb
  have hs := T.distortion.factor.le
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hs γ)
    (Real.rpow_lt_one hs T.distortion.strict hγ)).const_mul L

end
end Flows.Framework.YoungStructure.Realization
