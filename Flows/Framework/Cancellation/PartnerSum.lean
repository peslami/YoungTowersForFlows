module

public import Flows.Framework.Cancellation.PartnerBand

/-! # Summation of changes of partner over retained factors -/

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
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} [IsFiniteMeasure π₀]
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
variable {G : Boxes.Data X Y} {b ρ σ A : ℝ} {k : ℕ}
    {q : Measure ((X × X) × (ℕ → ι))}

section
variable {E J : Type*} [MeasurableSpace E] [MeasurableSpace J]

/-- Additivity before a common replacement.
The same kernel acts on both incoming measures. -/
theorem add_joint (m n : Measure E) [IsFiniteMeasure m] [IsFiniteMeasure n]
    (κ : Kernel E J) [IsFiniteKernel κ] :
    (m+n).compProd κ = m.compProd κ + n.compProd κ := by
  ext S hs
  rw [add_apply,Measure.compProd_apply hs,Measure.compProd_apply hs,
    Measure.compProd_apply hs,lintegral_add_measure]

/-- Dyadic summation of squared errors.
Partition the retained set at the successive powers of two.
A finite cutoff suffices even when the original factor is
unbounded. -/
theorem factor_sum {Λ : Ω → ℝ} (hm : Measurable Λ) (hl : ∀ z, 1 ≤ Λ z)
    {S : Set Ω} (hs : MeasurableSet S) (hr : 0 < R) (hu : ∀ z ∈ S, Λ z ≤ R)
    {ξ : Set Ω → Measure E} (hz : ξ ∅ = 0)
    (ha : ∀ A B : Set Ω, Disjoint A B → MeasurableSet B → ξ (A ∪ B) = ξ A + ξ B)
    {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) (hK : 0 ≤ K) (he : η < γ₁)
    (hb : ∀ L : ℝ, 1 ≤ L → ∀ U : Set Ω, MeasurableSet U →
      (∀ z ∈ U, L ≤ Λ z ∧ Λ z ≤ 2*L) →
      Integrable f (ξ U) ∧ Real.sqrt (∫ z, f z ∂ξ U) ≤ L^(η-γ₁)*K) :
    Integrable f (ξ S) ∧ Real.sqrt (∫ z, f z ∂ξ S) ≤ K/(1-(2:ℝ)^(η-γ₁)) := by
  let b := (2:ℝ)^(η-γ₁)
  have hb₀ : 0 ≤ b := by unfold b; positivity
  have hb₁ : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr he)
  let T := fun n : ℕ => S ∩ {z | Λ z < (2:ℝ)^n}
  have ht (n : ℕ) : Integrable f (ξ (T n)) ∧
      Real.sqrt (∫ z, f z ∂ξ (T n)) ≤ (1-b^n)*(K/(1-b)) := by
    induction n with
    | zero =>
      have h₀ : T 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun z hx =>
        (not_lt_of_ge (hl z)) (by simpa using hx.2)
      simp [h₀,hz]
    | succ n ih =>
      let U := S ∩ {z | (2:ℝ)^n ≤ Λ z ∧ Λ z < 2*2^n}
      have hU : MeasurableSet U := hs.inter ((measurableSet_le measurable_const hm).inter
        (measurableSet_lt hm measurable_const))
      have heq : T (n+1) = T n ∪ U := by
        ext z
        simp only [T,U,mem_union,mem_inter_iff,mem_ofPred_eq,pow_succ']
        have hp : 0 < (2:ℝ)^n := by positivity
        grind
      have hd : Disjoint (T n) U := disjoint_left.mpr fun _ hx hy => not_lt_of_ge hy.2.1 hx.2
      obtain ⟨hi,hj⟩ := hb (2^n) (one_le_pow₀ (by norm_num)) U hU fun _ hx =>
        ⟨hx.2.1,hx.2.2.le⟩
      rw [pow_rpow_swap (by norm_num : (0:ℝ) ≤ 2)] at hj
      rw [heq,ha _ _ hd hU,integral_add_measure ih.1 hi]
      refine ⟨ih.1.add_measure hi,?_⟩
      have hx : 0 ≤ ∫ z, f z ∂ξ (T n) := integral_nonneg hf
      have hy : 0 ≤ ∫ z, f z ∂ξ U := integral_nonneg hf
      refine le_trans (b := Real.sqrt (∫ z, f z ∂ξ (T n)) + Real.sqrt (∫ z, f z ∂ξ U))
        (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩) ((add_le_add ih.2 hj).trans_eq ?_)
      · rw [add_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
        linarith [mul_nonneg (Real.sqrt_nonneg (∫ z, f z ∂ξ (T n)))
          (Real.sqrt_nonneg (∫ z, f z ∂ξ U))]
      change (1-b^n)*(K/(1-b)) + b^n*K = _
      rw [pow_succ]
      have hpos := sub_pos.mpr hb₁
      field_simp
      ring
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hr)
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow,inv_lt_inv₀ (by positivity) hr] at hn
  have heq : T n = S := inter_eq_left.mpr fun z hx => (hu z hx).trans_lt hn
  specialize ht n
  rw [heq] at ht
  exact ⟨ht.1,ht.2.trans (mul_le_of_le_one_left
    (div_nonneg hK (sub_nonneg.mpr hb₁.le)) (sub_le_self _ (pow_nonneg hb₀ _)))⟩
end

/-- Additivity of continuing measures.
Initial restrictions can be combined after any number
of common replacements and inverse returns. -/
theorem pairEvolution_add (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (q q' : Measure ((X × X) × (ℕ → ι))) [IsFiniteMeasure q] [IsFiniteMeasure q']
    (start k : ℕ) :
    V.pairEvolution h (q+q') start k =
      V.pairEvolution h q start k + V.pairEvolution h q' start k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let _ := V.pairEvolution_finite h q start k
    let _ := V.pairEvolution_finite h q' start k
    rw [pairEvolution,pairEvolution,pairEvolution,ih]
    split
    · exact Measure.map_add _ _ (measurable_pairBack T)
    rw [add_joint,Measure.map_add _ _ measurable_replacedPair,
      Measure.map_add _ _ (measurable_pairBack T)]

/-- Evolution of zero.
No new mass enters at later steps. -/
theorem pairEvolution_zero (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (start k : ℕ) : V.pairEvolution h 0 start k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pairEvolution,ih]
    split <;> simp

/-- Joint measure from a restricted family.
Restrict before projecting the initial variables. At the
chosen depth retain the old and new pasts together. -/
def bandJoint (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (π₀ : Measure Ω) (p : Ω → (X × X) × (ℕ → ι)) (start k : ℕ) (S : Set Ω) :=
  (V.pairEvolution h ((π₀.restrict S).map p) start k).compProd (V.pairKernel h)

/-- Joint measure on disjoint bands.
The restriction identity passes through all previous steps. -/
theorem bandJoint_union (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (π₀ : Measure Ω) [IsFiniteMeasure π₀] (hp : Measurable p) (start k : ℕ)
    (S U : Set Ω) (hd : Disjoint S U) (hu : MeasurableSet U) :
    V.bandJoint h π₀ p start k (S ∪ U) =
      V.bandJoint h π₀ p start k S + V.bandJoint h π₀ p start k U := by
  let _ := V.pairEvolution_finite h ((π₀.restrict S).map p) start k
  let _ := V.pairEvolution_finite h ((π₀.restrict U).map p) start k
  unfold bandJoint
  rw [Measure.restrict_union hd hu,Measure.map_add _ _ hp,V.pairEvolution_add,add_joint]

/-- Total error from a change of partner.
The tail exponent exceeds the width exponent. Summing
the dyadic bands therefore costs a constant independent
of the cutoff and the initial number of returns. -/
theorem partner_sum (hb : b < 1) (hd : 0 ≤ D) (hβ : 0 < β) :
    ∃ A σ : ℝ, 0 ≤ A ∧ 0 < σ ∧ σ < 1 ∧
    ∀ {G : Boxes.Data X Y} {Z : Set X} {weights : Set (X → ℝ≥0∞)}
      {α r ρ t a C γ η γ₁ L R : ℝ} {π₀ : Measure Ω} [IsFiniteMeasure π₀]
      {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
      (h : Geometry T.ν V.stableMeasure Z weights D α r G)
      (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ),
      0 < r → 0 ≤ ρ → ρ ≤ t → r^(1+β/2) ≤ t → t ≤ 1 →
      Measurable p → Measurable Λ → (∀ z, 1 ≤ Λ z) → 0 ≤ L →
      (∀ U : Set Ω, MeasurableSet U → ∀ E : ℝ, (∀ z ∈ U, Λ z ≤ E) →
        FullTests ((π₀.restrict U).map p) (V.ReachablePair G D b β r (D*ρ*E) 0)) →
      (∀ E : ℝ, 1 ≤ E → (π₀.restrict {z | E ≤ Λ z}).map (pairEndpoint true ∘ p) ≤
        ENNReal.ofReal (L * E^(-2*γ₁)) • V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))) →
      ∀ {v : X → ℝ → ℝ}, EntryEstimates T v γ C a → 0 ≤ C → 0 < a →
      0 < η → η ≤ 1 → η < γ₁ → ∀ start k n i : ℕ, start ≤ k →
      (k : ℝ) ≤ Real.log (1/r) → ∀ S : Set Ω, MeasurableSet S → 0 < R →
      (∀ z ∈ S, Λ z ≤ R) →
      let m := V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))
      let W := V.entryDifference (V.symbolicBoxes G) v n i η t
      let ξ := V.bandJoint (V.symbolic_geometry h) π₀ p start k S
      Integrable (V.partnerEnergy W) ξ ∧
      Real.sqrt (∫ z, V.partnerEnergy W z ∂ξ) ≤
        (5 * Real.sqrt (L * Real.exp (H.C*ε.val*((k:ℝ)+1))) * (2*A)^η * (σ^η)^k *
          V.entryWidth m (V.symbolicBoxes G) v n i η) / (1-(2:ℝ)^(η-γ₁)) := by
  obtain ⟨A,σ,hA,hs,hs',hu⟩ := partner_scale hb hd hβ
  refine ⟨A,σ,hA,hs,hs',?_⟩
  intro G Z weights α r ρ t a C γ η γ₁ L R π₀ hfin p Λ h H ε hr hρ hρ' ht ht'
    hp hm hΛ hl hq hn v hv hc ha he he' hγ start k n i hk hk' S hS hR hL m W ξ
  let _ : IsFiniteMeasure m := (V.weightedBase_visit H ⟨ε,rfl⟩).1
  have hg := V.symbolic_geometry h
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hw := ((V.entryWidth_bounds (m := m) hg hv hc ha he.le he' n i).2 t ⟨ht₀,ht'⟩).2
  have hw' : 0 ≤ V.entryWidth m (V.symbolicBoxes G) v n i η := (Real.sqrt_nonneg _).trans hw
  refine factor_sum (ξ := V.bandJoint hg π₀ p start k) hm hΛ hS hR hL ?_
    (V.bandJoint_union hg π₀ hp start k) (fun _ => shiftEnergy_nonneg _ _) (by positivity) hγ ?_
  · simp [bandJoint,V.pairEvolution_zero]
  intro E hE U hU hE'
  have hle : U ⊆ {z | E ≤ Λ z} := fun z hz => (hE' z hz).1
  have hj := (Measure.map_mono (Measure.restrict_mono_set π₀ hle)
    ((measurable_pairEndpoint true).comp hp)).trans (hn E hE)
  rw [← Measure.map_map (measurable_pairEndpoint true) hp] at hj
  have hx := V.partner_band h H ε hb hd hr hρ (zero_lt_one.trans_le hE) hl hA hs
    (hq U hU (2*E) fun z hz => (hE' z hz).2) hj hv hc ha he he' n i ht₀ ht' hk
      (hu hr hρ hρ' (by linarith) hk' ht)
  rw [← mul_assoc (E^(η-γ₁))]
  exact hx

end
end Flows.Framework.YoungStructure.Realization
