module

public import ErgodicTheory.Entropy.Conditional

/-! # Monotonicity and the equality case for conditional entropy

Apply integrated concavity to the midpoint of two conditional projections.
Strict concavity gives equality of the projections on every cell. -/

@[expose] public section

open MeasureTheory Filter Real Set
noncomputable section
namespace FlowEntropy
variable {X D E : Type*} {m n : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
  {a : X → D} {b : X → E}

variable [IsProbabilityMeasure μ] {f g : X → ℝ}

theorem integrated_le (hm : m ≤ mX)
    (hf : Integrable f μ) (hf' : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) 1)
    (hg : Integrable g μ) (hg' : ∀ᵐ x ∂μ, g x ∈ Icc (0:ℝ) 1)
    (h : μ[f | m] =ᵐ[μ] g) :
    ∫ x, negMulLog (f x) ∂μ ≤ ∫ x, negMulLog (g x) ∂μ := by
  have hj := concaveOn_negMulLog.condExp_map_le hm
    continuous_negMulLog.continuousOn.upperSemicontinuousOn
    (show ∀ᵐ x ∂μ, f x ∈ Ici (0:ℝ) from hf'.mono fun _ hh => hh.1) isClosed_Ici
    hf (integrable_phi hf hf')
  change ∫ x, (negMulLog ∘ f) x ∂μ ≤ _
  rw [← integral_condExp hm]
  refine integral_mono_ae integrable_condExp (integrable_phi hg hg') ?_
  filter_upwards [hj,h] with x h₁ h₂
  simpa only [Function.comp_apply,h₂] using h₁

theorem integrated_eq (hm : m ≤ mX)
    (hf : Integrable f μ) (hf' : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) 1)
    (hg : Integrable g μ) (hg' : ∀ᵐ x ∂μ, g x ∈ Icc (0:ℝ) 1)
    (h : μ[f | m] =ᵐ[μ] g) (hgm : StronglyMeasurable[m] g)
    (he : ∫ x, negMulLog (f x) ∂μ = ∫ x, negMulLog (g x) ∂μ) : f =ᵐ[μ] g := by
  let c := (2:ℝ)⁻¹
  have hc : 0 < c := by norm_num [c]
  have hs : c + c = 1 := by norm_num [c]
  let u := c • f + c • g
  have hu : Integrable u μ := (hf.smul c).add (hg.smul c)
  have hu' : ∀ᵐ x ∂μ, u x ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hf',hg'] with x a b
    exact convex_Icc _ _ a b hc.le hc.le hs
  have hup : μ[u | m] =ᵐ[μ] g := by
    have h₁ := condExp_add (hf.smul c) (hg.smul c) m
    filter_upwards [h₁,condExp_smul (μ:=μ) c f m,condExp_smul (μ:=μ) c g m,h]
      with x a b d e
    dsimp only [u]
    rw [a,Pi.add_apply,b,d,Pi.smul_apply,Pi.smul_apply,e,
      condExp_of_stronglyMeasurable hm hgm hg,← add_smul,hs,one_smul]
  let v := c • (negMulLog ∘ f) + c • (negMulLog ∘ g)
  have hi := integrable_phi hf hf'
  have hj := integrable_phi hg hg'
  have hv : Integrable v μ := (hi.smul c).add (hj.smul c)
  have hle : v ≤ᵐ[μ] negMulLog ∘ u := by
    filter_upwards [hf',hg'] with x a b
    exact concaveOn_negMulLog.2 a.1 b.1 hc.le hc.le hs
  have hvu : v =ᵐ[μ] negMulLog ∘ u := by
    apply (integral_eq_iff_of_ae_le hv (integrable_phi hu hu') hle).mp
    apply le_antisymm (integral_mono_ae hv (integrable_phi hu hu') hle)
    apply (integrated_le hm hu hu' hg hg' hup).trans
    dsimp only [v,Pi.add_apply]
    rw [integral_add (hi.smul c) (hj.smul c)]
    simp only [Pi.smul_apply,integral_smul]
    simp only [Function.comp_apply,he,← add_smul,hs,one_smul,le_refl]
  filter_upwards [hvu,hf',hg'] with x e a b
  by_contra hn
  exact (strictConcaveOn_negMulLog.2 a.1 b.1 hn hc hc hs).ne e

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

theorem H_antitone (hmn : m ≤ n) (hn : n ≤ mX) (ha : Measurable a) :
    H μ n a ≤ H μ m a := by
  apply Finset.sum_le_sum
  intro d _
  exact integrated_le (hmn.trans hn) integrable_condExp (weight_mem hn ha d)
    integrable_condExp (weight_mem (hmn.trans hn) ha d) (condExp_condExp_of_le hmn hn)

theorem H_eq_iff (hmn : m ≤ n) (hn : n ≤ mX) (ha : Measurable a) :
    H μ m a = H μ n a ↔ ∀ d, μ[ind a d | m] =ᵐ[μ] μ[ind a d | n] := by
  have hm := hmn.trans hn
  constructor
  · intro h d
    have he : (∫ x, negMulLog (μ[ind a d | n] x) ∂μ) =
        ∫ x, negMulLog (μ[ind a d | m] x) ∂μ := by
      unfold H at h
      exact ((Finset.sum_eq_sum_iff_of_le (fun i _ => integrated_le hm integrable_condExp
        (weight_mem (μ:=μ) hn ha i) integrable_condExp (weight_mem hm ha i)
        (condExp_condExp_of_le hmn hn))).mp h.symm) d (Finset.mem_univ _)
    exact (integrated_eq hm integrable_condExp (weight_mem hn ha d)
      integrable_condExp (weight_mem hm ha d) (condExp_condExp_of_le hmn hn)
      stronglyMeasurable_condExp he).symm
  · intro h
    apply Finset.sum_congr rfl
    intro d _
    exact integral_congr_ae ((h d).mono fun _ e => congrArg negMulLog e)

omit [Fintype D] in
theorem ind_meas (ha : Measurable a) (d : D) : StronglyMeasurable (ind a d) :=
  stronglyMeasurable_const.indicator (ha (measurableSet_singleton d))

theorem H_self (ha : Measurable a) : H μ mX a = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro d _
  rw [condExp_of_stronglyMeasurable le_rfl (ind_meas ha d) (integrable_ind ha d)]
  have e : (fun x => negMulLog (ind a d x)) = (fun _ => (0:ℝ)) := by
    ext x
    rw [ind_apply]
    split <;> simp
  rw [e, integral_zero]

theorem H_zero_iff (hm : m ≤ mX) (ha : Measurable a) :
    H μ m a = 0 ↔ ∀ d, μ[ind a d | m] =ᵐ[μ] ind a d := by
  rw [← H_self (μ:=μ) ha, H_eq_iff hm le_rfl ha]
  exact forall_congr' fun d => by
    rw [condExp_of_stronglyMeasurable le_rfl (ind_meas ha d) (integrable_ind ha d)]

end FlowEntropy
end
