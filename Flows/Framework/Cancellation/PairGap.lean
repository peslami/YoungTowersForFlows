module

public import Flows.Framework.Cancellation.InitialPairs

/-! # Height differences of paired profiles -/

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

/-- Difference at two endpoints.
At the common past and the same unstable height subtract
the value at the second future from the value at the first. -/
def pairGap (U : X × (ℕ → ι) → ℝ → ℝ) (p : (X × X) × (ℕ → ι)) (s : ℝ) :=
  U (pairEndpoint false p) s - U (pairEndpoint true p) s

omit [MetricSpace X] in
/-- Measurable difference.
Allow both endpoints to depend on arbitrary initial variables. -/
theorem measurable_pairGap (hu : Measurable (uncurry U)) (hp : Measurable p) :
    Measurable (uncurry (pairGap U ∘ p)) := by
  have hm (j : Bool) : Measurable (fun q : Ω × ℝ => U (pairEndpoint j (p q.1)) q.2) :=
    hu.comp (((measurable_pairEndpoint j).comp (hp.comp measurable_fst)).prodMk measurable_snd)
  exact (hm false).sub (hm true)

/-- Uniform estimate after transport.
The common elapsed time preserves each height norm. The
same scale bound works for all increments and return depths. -/
theorem transported_gap (h : Boxes.Geometry ν μ Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (he : 0 ≤ η) (he' : η ≤ 1) (ht : 0 < t) (n i k : ℕ) (hp : Measurable p) :
    let F := V.transported (V.entryDifference B v n i η t) k
    Measurable (uncurry (pairGap F ∘ p)) ∧
    ∀ z, HeightBound (pairGap F (p z)) (4*C*a^(-η)) := by
  intro F
  obtain ⟨hm,hb⟩ := V.entryDifference_bounds h hv n i η ht
  have hf : Measurable (uncurry F) := V.measurable_transport hm k
  have hs (q : X × (ℕ → ι)) : Measurable (F q) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hw (q : X × (ℕ → ι)) : HeightBound (F q) (2*C*a^(-η)) := by
    apply ((hb ((backward T.B)^[k] q)).mono (translate_scale hc ha ht he he')).translated
      (a := -elapsed tail V.previousTime k q.2)
    exact Eventually.of_forall fun s => by simp [F,transported]
  refine ⟨measurable_pairGap hf hp,fun z => ?_⟩
  rw [show 4*C*a^(-η) = 2*(2*C*a^(-η)) by ring]
  exact (hw (pairEndpoint false (p z))).difference (hw (pairEndpoint true (p z))) (hs _) (hs _)

/-- Cost on a restricted set.
The contribution of a set is bounded by the uniform estimate
times the square root of its incoming mass. -/
theorem transported_gap_cost (h : Boxes.Geometry ν μ Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (he : 0 ≤ η) (he' : η ≤ 1) (ht : 0 < t) (n i k : ℕ) (hp : Measurable p) (S : Set Ω) :
    let F := V.transported (V.entryDifference B v n i η t) k
    productHeight (π₀.restrict S) (pairGap F ∘ p) ≤ Real.sqrt (π₀.real S) * (4*C*a^(-η)) := by
  intro F
  obtain ⟨hm,hb⟩ := V.transported_gap h hv hc ha he he' ht n i k hp
  have hw := (HeightBound.product (m := π₀.restrict S) hm hb (by positivity)).2
  simpa only [measureReal_def,Measure.restrict_apply_univ] using hw

omit [MetricSpace X] [IsFiniteMeasure π₀] in
/-- Mass of a restricted family.
Test the endpoint domination on the full target space. -/
theorem endpoint_mass {m : Measure (X × (ℕ → ι))} [IsFiniteMeasure m]
    {f : Ω → X × (ℕ → ι)} (hf : Measurable f) {S : Set Ω} {A : ℝ} (ha : 0 ≤ A)
    (hn : (π₀.restrict S).map f ≤ ENNReal.ofReal A • m) :
    π₀.real S ≤ A * m.real univ := by
  have he := hn univ
  rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,
    smul_apply,smul_eq_mul] at he
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha] using
    ENNReal.toReal_mono (by finiteness) he

omit [MetricSpace X] in
/-- Large factors.
At the cutoff the second endpoint tail gives a gain of
half the product of the two exponents in the norm. -/
theorem large_factor_mass {m : Measure (X × (ℕ → ι))} [IsFiniteMeasure m]
    (hp : Measurable p) (hl : 0 ≤ L) (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < β)
    (hn : ∀ u : ℝ, 1 ≤ u → (π₀.restrict {z | u ≤ Λ z}).map (pairEndpoint true ∘ p) ≤
      ENNReal.ofReal (L * u^(-2*γ₁)) • m) :
    Real.sqrt (π₀.real {z | a^(-β/2) < Λ z}) ≤
      Real.sqrt (L * m.real univ) * a^(β*γ₁/2) := by
  have hu : 1 ≤ a^(-β/2) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge ha ha'
      (by linarith : -β/2 ≤ 0)
  have ht := endpoint_mass ((measurable_pairEndpoint true).comp hp)
    (show 0 ≤ L * (a^(-β/2))^(-2*γ₁) by positivity) (hn _ hu)
  have hs := measureReal_mono (μ := π₀)
    (show {z | a^(-β/2) < Λ z} ⊆ {z | a^(-β/2) ≤ Λ z} from fun z h => (show a^(-β/2) < Λ z from h).le)
  refine Real.sqrt_le_iff.mpr ⟨by positivity,(hs.trans ht).trans_eq ?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul ha.le,
    ← Real.rpow_mul_natCast ha.le]
  simp only [Nat.cast_ofNat]
  rw [show -β/2 * (-2*γ₁) = β*γ₁/2 * 2 by ring]
  ring

/-- Large-factor contribution.
The estimate applies before any common changes, uniformly
in the number of initial inverse returns. -/
theorem large_factor_cost (h : Boxes.Geometry ν μ Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a) (ha' : a ≤ 1)
    (he : 0 ≤ η) (he' : η ≤ 1) (ht : 0 < t) (n i k : ℕ)
    {m : Measure (X × (ℕ → ι))} [IsFiniteMeasure m]
    (hp : Measurable p) (hl : 0 ≤ L) (hb : 0 < β)
    (hn : ∀ u : ℝ, 1 ≤ u → (π₀.restrict {z | u ≤ Λ z}).map (pairEndpoint true ∘ p) ≤
      ENNReal.ofReal (L * u^(-2*γ₁)) • m) :
    let F := V.transported (V.entryDifference B v n i η t) k
    productHeight (π₀.restrict {z | a^(-β/2) < Λ z}) (pairGap F ∘ p) ≤
      4*C*Real.sqrt (L * m.real univ)*a^(-η+β*γ₁/2) := by
  intro F
  refine (V.transported_gap_cost h hv hc ha he he' ht n i k hp _).trans ?_
  refine (mul_le_mul_of_nonneg_right (large_factor_mass hp hl ha ha' hb hn)
    (by positivity : 0 ≤ 4*C*a^(-η))).trans_eq ?_
  rw [Real.rpow_add ha]
  ring

end
end Flows.Framework.YoungStructure.Realization
