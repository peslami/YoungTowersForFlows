module

public import ErgodicTheory.Entropy.Concavity
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Conditional entropy of a join

Factor the finer projection through the extra label and evaluate it at one fixed
label value. Integrating with the weight of that fiber avoids division by zero. -/

@[expose] public section

open MeasureTheory Filter Real Set
noncomputable section
namespace FlowEntropy
variable {X D E : Type*} {m n : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
  {a : X → D} {b : X → E}

variable [MeasurableSpace E]

omit mX in
theorem on_fiber {f : X → ℝ} (hf : Measurable[m ⊔ MeasurableSpace.comap b inferInstance] f)
    (e : E) : ∃ g : X → ℝ, Measurable[m] g ∧ ∀ x, b x = e → f x = g x := by
  have hh : Measurable[(m.prod inferInstance).comap (fun x => (id x, b x))] f := by
    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.comap_id]
    exact hf
  let : MeasurableSpace X := m
  obtain ⟨g,hg,rfl⟩ := hh.exists_eq_measurable_comp
  refine ⟨fun x => g (x,e),hg.comp (measurable_id.prodMk measurable_const),?_⟩
  intro x hx
  simp [hx]

variable [IsProbabilityMeasure μ] [MeasurableSingletonClass E]

omit mX [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem ind_mul (b : X → E) (e : E) (f : X → ℝ) :
    ind b e * f = (b ⁻¹' {e}).indicator f := by
  classical
  ext x
  by_cases h : b x = e <;> simp [h,Set.indicator]

omit mX [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem ind_pair (a : X → D) (b : X → E) (d : D) (e : E) :
    ind (fun x => (a x,b x)) (d,e) = ind b e * ind a d := by
  classical
  ext x
  by_cases h : b x = e <;> simp [h]

theorem fiber_projection (hb : Measurable b)
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Measurable[m] g) (e : E)
    (h : ∀ x, b x = e → f x = g x) :
    μ[ind b e * f | m] =ᵐ[μ] μ[ind b e | m] * g := by
  have he : ind b e * f = ind b e * g := by
    classical
    ext x
    by_cases h' : b x = e
    · simp [h',h x h']
    · simp [h']
  have hi : Integrable (ind b e * f) μ := by
    rw [ind_mul]
    exact hf.indicator (hb (measurableSet_singleton e))
  rw [he] at hi ⊢
  exact condExp_mul_of_stronglyMeasurable_right hg.stronglyMeasurable hi (integrable_ind hb e)

variable [MeasurableSpace D] [MeasurableSingletonClass D]

theorem weighted_pair (hm : m ≤ mX) (ha : Measurable a) (hb : Measurable b)
    (d : D) (e : E) :
    ∀ᵐ x ∂μ, negMulLog (μ[ind (fun y => (a y,b y)) (d,e) | m] x) =
      μ[ind (fun y => (a y,b y)) (d,e) | m] x * (-log (μ[ind b e | m] x)) +
      μ[ind b e * (negMulLog ∘ μ[ind a d | m ⊔ MeasurableSpace.comap b inferInstance]) | m] x := by
  let n := m ⊔ MeasurableSpace.comap b inferInstance
  have hn : n ≤ mX := sup_le hm hb.comap_le
  have hmn : m ≤ n := le_sup_left
  have hbn : Measurable[n] b := Measurable.of_comap_le le_sup_right
  let r := μ[ind a d | n]
  obtain ⟨g,hg,h⟩ := on_fiber (show Measurable[n] r from
    stronglyMeasurable_condExp.measurable) e
  let : MeasurableSpace X := mX
  have hj : μ[ind (fun y => (a y,b y)) (d,e) | m] =ᵐ[μ] μ[ind b e | m] * g := by
    rw [ind_pair]
    apply (condExp_condExp_of_le hmn hn).symm.trans
    refine EventuallyEq.trans ?_ (fiber_projection hb (f:=r) integrable_condExp hg e h)
    exact condExp_congr_ae (condExp_mul_of_stronglyMeasurable_left (ind_meas (mX:=n) hbn e)
      (by rw [← ind_pair]; exact integrable_ind (ha.prodMk hb) _) (integrable_ind ha d))
  have he := fiber_projection hb (integrable_weight (μ:=μ) hn ha d)
    (continuous_negMulLog.measurable.comp hg) e (fun x hx => congrArg negMulLog (h x hx))
  filter_upwards [hj,he] with x h₁ h₂
  change negMulLog _ = _ + μ[ind b e * (negMulLog ∘ r) | m] x
  rw [h₁,h₂, Pi.mul_apply, Pi.mul_apply,Function.comp_apply,negMulLog_mul]
  simp only [negMulLog_def]
  ring

end FlowEntropy
end

open MeasureTheory Filter Real Set
noncomputable section
namespace FlowEntropy
variable {X D E : Type*} {m n : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
  {a : X → D} {b : X → E}
variable [IsProbabilityMeasure μ]
  [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
  [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]

omit [Fintype E] in
theorem sum_pair (hm : m ≤ mX) (ha : Measurable a) (hb : Measurable b) (e : E) :
    ∀ᵐ x ∂μ, (∑ d, negMulLog (μ[ind (fun y => (a y,b y)) (d,e) | m] x)) =
      negMulLog (μ[ind b e | m] x) +
      ∑ d, μ[ind b e * (negMulLog ∘ μ[ind a d | m ⊔ MeasurableSpace.comap b inferInstance]) | m] x := by
  classical
  have he : (∑ d, ind (fun y => (a y,b y)) (d,e)) = ind b e := by
    ext x
    simp only [Finset.sum_apply, ind_pair,Pi.mul_apply,← Finset.mul_sum]
    simp
  have hs := condExp_finsetSum (μ:=μ) (s:=Finset.univ)
    (f:=fun d => ind (fun y => (a y,b y)) (d,e))
    (fun d _ => integrable_ind (ha.prodMk hb) _) m
  rw [he] at hs
  filter_upwards [hs,ae_all_iff.mpr (fun d => weighted_pair (μ:=μ) hm ha hb d e)] with x h h'
  rw [Finset.sum_congr rfl (fun d _ => h' d), Finset.sum_add_distrib,← Finset.sum_mul]
  rw [Finset.sum_apply] at h
  rw [← h]
  simp [negMulLog_def]

omit [Fintype E] in
theorem fiber_integral (hm : m ≤ mX) (ha : Measurable a) (hb : Measurable b) (e : E) :
    (∑ d, ∫ x, negMulLog (μ[ind (fun y => (a y,b y)) (d,e) | m] x) ∂μ) =
      (∫ x, negMulLog (μ[ind b e | m] x) ∂μ) +
      ∑ d, ∫ x, (ind b e * (negMulLog ∘ μ[ind a d | m ⊔ MeasurableSpace.comap b inferInstance])) x ∂μ := by
  calc
    _ = ∫ x, ∑ d, negMulLog (μ[ind (fun y => (a y,b y)) (d,e) | m] x) ∂μ := by
      exact (integral_finsetSum _ fun d _ => integrable_weight hm (ha.prodMk hb) (d,e)).symm
    _ = _ := by
      rw [integral_congr_ae (sum_pair hm ha hb e)]
      rw [integral_add]
      case hf => exact integrable_weight hm hb e
      case hg => exact integrable_finsetSum _ fun d _ => integrable_condExp
      congr 1
      rw [integral_finsetSum _ fun d _ => integrable_condExp]
      exact Finset.sum_congr rfl fun d _ => integral_condExp hm

theorem H_chain (hm : m ≤ mX) (ha : Measurable a) (hb : Measurable b) :
    H μ m (fun x => (a x,b x)) = H μ m b + H μ (m ⊔ MeasurableSpace.comap b inferInstance) a := by
  classical
  unfold H
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [fiber_integral hm ha hb]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  let g := negMulLog ∘ μ[ind a d | m ⊔ MeasurableSpace.comap b inferInstance]
  have hi : Integrable g μ := integrable_weight (sup_le hm hb.comap_le) ha d
  have hf (e : E) : Integrable (ind b e * g) μ := by
    rw [ind_mul]
    exact hi.indicator (hb (measurableSet_singleton e))
  rw [← integral_finsetSum _ (fun e _ => hf e)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp [g]

end FlowEntropy
end
