import Flows.Billiards3D.Coding.GlobalConstancy
import ErgodicTheory.HopfMixing

/-! # Mixing of the collision map from weak limits

The collision map is mixing.  The proof combines the general statement
`HopfMixing.mixing_of_dense` with the constancy theorem `constant_mass` for
the coded collision map, which contains the connectivity on every scatterer and the
propagation of constants from one scatterer to another. -/

open Set Billiard3D MeasureTheory Filter
open scoped Topology ENNReal Uniformity

noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Coding

/-- The two-sided shift. -/
def translation (D : Type*) [MeasurableSpace D] : (ℤ → D) ≃ᵐ (ℤ → D) where
  toFun w i := w (i + 1)
  invFun w i := w (i - 1)
  left_inv w := by ext i; simp
  right_inv w := by ext i; simp
  measurable_toFun := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.2 fun _ => measurable_pi_apply _

section Shift
variable {D : Type*}

theorem translation_iter [MeasurableSpace D] (w : ℤ → D) (n : ℕ) :
    (translation D)^[n] w = fun i => w (i + n) :=
  advance_iter w n

theorem translation_symm_iter [MeasurableSpace D] (w : ℤ → D) (n : ℕ) :
    (translation D).symm^[n] w = fun i => w (i - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    change w (i - 1 - n) = _
    congr 1
    push_cast
    ring

/-- The two names have the same letters at all late times, in the future for
`back = false` and in the past for `back = true`. -/
def Agree (back : Bool) (w u : ℤ → D) : Prop :=
  ∀ᶠ n : ℕ in atTop, w (signedIndex back n) = u (signedIndex back n)

theorem Agree.translate {back : Bool} {w u : ℤ → D} (h : Agree back w u) (k : ℤ) :
    Agree back (fun i => w (i + k)) (fun i => u (i + k)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨N + k.natAbs, fun n hn => ?_⟩
  cases back
  · have h' := hN (n + k).toNat (by omega)
    have e : signedIndex false (n + k).toNat = signedIndex false n + k := by
      simp only [signedIndex, Bool.false_eq_true, ite_false]; omega
    rwa [e] at h'
  · have h' := hN (n - k).toNat (by omega)
    have e : signedIndex true (n - k).toNat = signedIndex true n + k := by
      simp only [signedIndex, ite_true]; omega
    rwa [e] at h'

/-- A continuous function on the space of names takes values that approach each other
along the orbits of two names that agree at all late times. -/
theorem Agree.tendsto [UniformSpace D] [Finite D] {back : Bool}
    {w u : ℤ → D} (h : Agree back w u) {φ : (ℤ → D) → ℝ} (hφ : Continuous φ) :
    Tendsto (fun n : ℕ => φ (fun i => w (i + signedIndex back n)) -
      φ (fun i => u (i + signedIndex back n))) atTop (𝓝 0) := by
  have hu := CompactSpace.uniformContinuous_of_continuous hφ
  have hp : Tendsto (fun n : ℕ => ((fun i => w (i + signedIndex back n) : ℤ → D),
      (fun i => u (i + signedIndex back n) : ℤ → D))) atTop (𝓤 (ℤ → D)) := by
    rw [Pi.uniformity, tendsto_iInf]
    intro i
    rw [tendsto_comap_iff]
    refine (tendsto_diag_uniformity (fun n : ℕ => w (i + signedIndex back n)) atTop).congr' ?_
    filter_upwards [h.translate i] with n hn
    simp only [Function.comp_apply]
    rw [add_comm i, hn]
  have h' := tendsto_uniformity_iff_dist_tendsto_zero.1 (Tendsto.comp hu hp)
  exact tendsto_zero_iff_abs_tendsto_zero _ |>.2 h'

/-- **Mixing of a shift with finitely many letters.**  If every square integrable
function that is constant along the pairs of names that agree at all late times, in the
future and in the past, is constant, then the shift is mixing. -/
theorem mixing_of_agree [Finite D] [MeasurableSpace D] [DiscreteMeasurableSpace D]
    {m : Measure (ℤ → D)} [IsProbabilityMeasure m] (hm : MeasurePreserving (translation D) m m)
    (hc : ∀ g : Lp ℝ 2 m, HopfMixing.Saturated m (Agree false) g →
      HopfMixing.Saturated m (Agree true) g → ∃ c : ℝ, g =ᵐ[m] fun _ => c)
    {S U : Set (ℤ → D)} (hS : MeasurableSet S) (hU : MeasurableSet U) :
    Tendsto (fun n => m (S ∩ (translation D)^[n] ⁻¹' U)) atTop (𝓝 (m S * m U)) := by
  let : UniformSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  refine HopfMixing.mixing_of_dense hm (r := Agree false) (s := Agree true)
    (fun w u h => h.translate (-1))
    (Lp.boundedContinuousFunction_dense ℝ m (by norm_num : (2:ℝ≥0∞) ≠ ∞))
    (fun f hf => ?_) (fun f hf => ?_) hc hS hU
  · obtain ⟨φ, hφ⟩ := Lp.mem_boundedContinuousFunction_iff.1 hf
    refine ⟨φ, by rw [← hφ]; exact ContinuousMap.coeFn_toAEEqFun _ _, fun w u h => ?_⟩
    simpa [translation_iter, signedIndex] using h.tendsto φ.continuous
  · obtain ⟨φ, hφ⟩ := Lp.mem_boundedContinuousFunction_iff.1 hf
    refine ⟨φ, by rw [← hφ]; exact ContinuousMap.coeFn_toAEEqFun _ _, fun w u h => ?_⟩
    simpa [translation_symm_iter, signedIndex, sub_eq_add_neg] using h.tendsto φ.continuous

end Shift

variable {T : Table}

/-- A square integrable function of the coded state that is constant along the pairs of
names that agree at all late times, in the future and in the past, is constant. -/
theorem constant_of_saturated (hT : T.FiniteHorizon) (g : Lp ℝ 2 (mass hT))
    (hr : HopfMixing.Saturated (mass hT) (Agree false) g)
    (hs : HopfMixing.Saturated (mass hT) (Agree true) g) :
    ∃ c : ℝ, g =ᵐ[mass hT] fun _ => c := by
  obtain ⟨Y, hY, hY'⟩ := hr
  obtain ⟨Z, hZ, hZ'⟩ := hs
  have hg : Measurable g := (Lp.stronglyMeasurable g).measurable
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun V hV => ?_
  have h01 : mass hT (g ⁻¹' V) = 0 ∨ mass hT (g ⁻¹' V) = 1 := by
    refine constant_mass hT (hg hV) fun l => ?_
    have hl : ∀ᵐ w ∂mass hT, advance^[l] w ∈ Y ∧ advance^[l] w ∈ Z :=
      ((preserving hT).iterate l).quasiMeasurePreserving.ae (hY.and hZ)
    obtain ⟨R, hR, hm, hR'⟩ := hl.exists_measurable_mem
    refine ⟨R, hm, hR, fun w hw u hu => ?_⟩
    rintro ⟨back, h⟩
    have h' : Agree back (advance^[l] w) (advance^[l] u) := by
      rw [advance_iter, advance_iter]
      exact Agree.translate h l
    have e : g (advance^[l] w) = g (advance^[l] u) := by
      cases back
      · exact hY' _ (hR' w hw).1 _ (hR' u hu).1 h'
      · exact hZ' _ (hR' w hw).2 _ (hR' u hu).2 h'
    rw [mem_preimage, mem_preimage, e]
  rcases h01 with h | h
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h)
  · exact Or.inl ((mem_ae_iff_prob_eq_one (hg hV)).2 h)

/-- **The collision map is mixing.** -/
theorem mixing_of_weak_limits (hT : T.FiniteHorizon) : T.Mixing := by
  have := finite hT
  exact transfer hT fun S U hS hU =>
    mixing_of_agree (preserving hT) (constant_of_saturated hT) hS hU

end Flows.Billiards3D.Section.Polygon.Coding
end
