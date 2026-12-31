module

public import Flows.Framework.Cancellation.VariableEnergy

/-! # Shifts of normalized entry differences -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework

/-- Commuting the differences.
Take the difference at the variable shift first and then
bound the second difference by twice its height norm. -/
theorem normalized_energy {f : ℝ → ℝ} {K : ℝ} (hf : HeightBound f K)
    (hm : Measurable f) (b t c : ℝ) :
    shiftEnergy (fun s => c * (f s - f (s+t))) b ≤ 4*c^2 * shiftEnergy f b := by
  let g := fun s => f s - f (s+b)
  have hg : HeightBound g (Real.sqrt (shiftEnergy f b)) :=
    ⟨Real.sqrt_nonneg _,(hf.energy hm b).2.1,(Real.sq_sqrt (shiftEnergy_nonneg f b)).symm.le⟩
  have hw : Measurable g := hm.sub (hm.comp (measurable_id.add measurable_const))
  have he := (hg.energy hw t).2.2
  rw [mul_pow,Real.sq_sqrt (shiftEnergy_nonneg _ _)] at he
  have hh : (fun s => (c * (f s - f (s+t)) - c * (f (s+b) - f (s+b+t)))^2) =
      fun s => c^2 * (g s - g (s+t))^2 := by
    funext s
    unfold g
    rw [show s+t+b = s+b+t by ring,← mul_pow]
    ring
  unfold shiftEnergy
  rw [hh,integral_const_mul,mul_comm 4,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by norm_num at he; exact he) (sq_nonneg _)

end Flows.Framework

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
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {m : Measure (X × (ℕ → ι))} [IsFiniteMeasure m] {p : Ω → X × (ℕ → ι)}
    {Θ η t d : ℝ} {b : Ω → ℝ}

/-- Small shifts of normalized entry differences.
The square of the normalization combines with the bound for
increments up to d to give the ratio of the two scales. -/
theorem entry_small_shift (h : Boxes.Geometry ν μ Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (he : 0 ≤ η) (he' : η ≤ 1) (n i : ℕ) (ht : 0 < t) (ht' : t ≤ 1)
    (hp : Measurable p) (hΘ : 0 ≤ Θ) (hn : ρ.map p ≤ ENNReal.ofReal Θ • m)
    (hb : Measurable b) (hd : 0 < d) (hd' : d ≤ t) (hs : ∀ z, |b z| ≤ d) :
    (∫ z, shiftEnergy (V.entryDifference B v n i η t (p z)) (b z) ∂ρ) ≤
      24 * (Real.sqrt Θ * (d/t)^η * V.entryWidth m B v n i η)^2 := by
  have hm := (V.entryIterate_average h hv n i).1.1
  have hf := fun x => (V.entryIterate_bounds h hv n i x).1
  have hu := dominated_energy (A := d ^ η * V.entryWidth m B v n i η)
    hm hf hp hΘ hn hb hd hs (fun s hsd =>
      V.entry_increment h hv hc ha he he' n i hsd.1 hsd.2 (hd'.trans ht'))
  obtain ⟨hw,hk⟩ := V.entryDifference_bounds h hv n i η ht
  have hj := ((V.entryWidth_bounds (m := m) h hv hc ha he he' n i).2 t ⟨ht,ht'⟩)
  have hi := (unrestricted_energy hw hk hp hΘ hn hb hj.1 hj.2).1
  have hl := integral_mono hi (hu.1.const_mul (4 * (t ^ (-η))^2)) (fun z =>
    normalized_energy (hf (p z)) (hm.comp (measurable_const.prodMk measurable_id)) (b z) t _)
  rw [integral_const_mul] at hl
  refine hl.trans ((mul_le_mul_of_nonneg_left hu.2 (by positivity)).trans_eq ?_)
  rw [Real.div_rpow hd.le ht.le, Real.rpow_neg ht.le]
  ring

/-- For Lemma 6.3. Variable shifts of entry differences.
The shift may depend on all variables of the incoming measure.
Use the smaller of the unrestricted estimate and the estimate
at the shift scale, treating zero shifts directly. -/
theorem entry_variable_shift (h : Boxes.Geometry ν μ Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (he : 0 < η) (he' : η ≤ 1) (n i : ℕ) (ht : 0 < t) (ht' : t ≤ 1)
    (hp : Measurable p) (hΘ : 0 ≤ Θ) (hn : ρ.map p ≤ ENNReal.ofReal Θ • m)
    (hb : Measurable b) (hd : 0 ≤ d) (hs : ∀ z, |b z| ≤ d) :
    let W := V.entryDifference B v n i η t
    Integrable (fun z => shiftEnergy (W (p z)) (b z)) ρ ∧
    Real.sqrt (∫ z, shiftEnergy (W (p z)) (b z) ∂ρ) ≤
      5 * Real.sqrt Θ * min 1 ((d/t)^η) * V.entryWidth m B v n i η := by
  intro W
  obtain ⟨hw,hk⟩ := V.entryDifference_bounds h hv n i η ht
  have hj := (V.entryWidth_bounds (m := m) h hv hc ha he.le he' n i).2 t ⟨ht,ht'⟩
  have hA := (Real.sqrt_le_iff.mp hj.2).1
  obtain ⟨hi,hu⟩ := unrestricted_energy hw hk hp hΘ hn hb hj.1 hj.2
  refine ⟨hi,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  rcases le_total t d with htd|hdt
  · rw [min_eq_left (Real.one_le_rpow ((one_le_div ht).mpr htd) he.le),
      mul_one,mul_pow,mul_pow,Real.sq_sqrt hΘ]
    exact hu.trans (by gcongr; norm_num)
  rcases hd.eq_or_lt with hz|hd
  · have heq (z : Ω) : b z = 0 := abs_nonpos_iff.mp ((hs z).trans_eq hz.symm)
    simp [heq,shiftEnergy,hz.symm,Real.zero_rpow he.ne']
  rw [min_eq_right (Real.rpow_le_one (by positivity) ((div_le_one ht).mpr hdt) he.le)]
  apply (V.entry_small_shift h hv hc ha he.le he' n i ht ht' hp hΘ hn hb hd hdt hs).trans
  rw [mul_assoc 5,mul_assoc 5,mul_pow 5]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end
end Flows.Framework.YoungStructure.Realization
