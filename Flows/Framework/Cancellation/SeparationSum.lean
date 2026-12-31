module

public import Flows.Framework.Cancellation.ReachablePair

/-! # Summing the costs of separation along continuing pairs -/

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
variable {G : Boxes.Data X Y} {b ρ : ℝ} {q : Measure ((X × X) × (ℕ → ι))}

/-- Exceptional set test.
Test the measurable implication from separation to the
measurable hull of the two exceptional inverse images. -/
theorem reachable_exceptional (h : Geometry T.ν V.stableMeasure Z weights D α r G)
    {k : ℕ} (hb : b < 1) (hd : 0 ≤ D) (hr : 0 < r) (hR : 0 ≤ R)
    (hg : (max b 0)^k * R + D*r^(1+2*β)/(1-max b 0) ≤ r^(1-2*β))
    (hq : FullTests q (V.ReachablePair G D b β r R k)) :
    ∀ᵐ p ∂q, p ∈ separatedPairs (V.symbolicBoxes G) →
      p ∈ toMeasurable q (pairEndpoint false ⁻¹' (V.symbolicBoxes G).bad ∪
        pairEndpoint true ⁻¹' (V.symbolicBoxes G).bad) := by
  let S := separatedPairs (V.symbolicBoxes G)
  let A := pairEndpoint false ⁻¹' (V.symbolicBoxes G).bad ∪
    pairEndpoint true ⁻¹' (V.symbolicBoxes G).bad
  have hm := (measurable_separated (V.symbolic_geometry h)).compl.union
    (measurableSet_toMeasurable q A)
  have ht : ∀ᵐ p ∂q, p ∈ Sᶜ ∪ toMeasurable q A := by
    apply hq _ hm
    rintro _ ⟨_,l,l',s,u,hs,h₀,rfl⟩
    by_cases he : ((l k,l' k),s k) ∈ S
    · exact Or.inr (subset_toMeasurable q A (V.separated_bad (p := ((l k,l' k),s k))
        (hs.ready le_rfl) ((hs.gauge le_rfl hb hd hr hR h₀).trans (ENNReal.ofReal_le_ofReal hg)) he))
    exact Or.inl he
  exact ht.mono fun _ hp hs => hp.resolve_left fun hn => hn hs

omit [MetricSpace X] in
/-- Logarithmic horizon.
Reserve an eighth of the exceptional exponent to absorb
the number of terms and another eighth for endpoint growth. -/
theorem separation_horizon (ha : 0 < α) (hr : 0 < r) {N : ℕ}
    (hn : (N : ℝ) ≤ Real.log (1/r)) :
    (N : ℝ) ≤ (8/α)*r^(-α/8) ∧
    ∀ k < N, ∀ d : ℝ, d ≤ α/4 → Real.sqrt (Real.exp (d * (k : ℝ))) ≤ r^(-α/8) := by
  have he : r^(-α/8) = Real.exp (α/8 * Real.log (1/r)) := by
    rw [Real.rpow_def_of_pos hr,one_div,Real.log_inv]
    congr 1
    ring
  rw [he]
  constructor
  · have ht := Real.add_one_le_exp (α/8 * Real.log (1/r))
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    nlinarith
  intro k hk d hd
  have hk' : (k : ℝ) ≤ Real.log (1/r) := (Nat.cast_le.mpr hk.le).trans hn
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [sq,← Real.exp_add,Real.exp_le_exp]
  nlinarith

/-- Total separation cost.
Start with the retained pairs below the large-factor cutoff.
The comparison constant is independent of the weight, the
scale, the initial depth and the profile indices. -/
theorem separation_sum (hb : b < 1) (hd : 0 ≤ D) (ha : 0 < α) (hβ : 0 < β)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (he : 0 ≤ η) (he' : η ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ {G : Boxes.Data X Y} {Z : Set X} {weights : Set (X → ℝ≥0∞)}
      (h : Geometry T.ν V.stableMeasure Z weights D α r G)
      (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ),
      H.C * ε.val ≤ α/4 → (fun x => ENNReal.ofReal (H.w ε x)) ∈ weights →
      ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ r^(1-β) →
      ∀ {q : Measure ((X × X) × (ℕ → ι))} [IsFiniteMeasure q],
      FullTests q (V.ReachablePair G D b β r (D*ρ*r^(-β/2)) 0) →
      (∀ j, q.map (pairEndpoint j) ≤ ENNReal.ofReal L •
        V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))) →
      ∀ {v : X → ℝ → ℝ}, EntryEstimates T v γ C r → ∀ t : ℝ, 0 < t →
      ∀ (start N n : ℕ) (i : ℕ → ℕ), (N : ℝ) ≤ Real.log (1/r) →
      (∑ k ∈ Finset.range N,
        productHeight ((V.pairEvolution (V.symbolic_geometry h) q start k).restrict
          (separatedPairs (V.symbolicBoxes G)))
          (pairGap (V.entryDifference (V.symbolicBoxes G) v n (i k) η t))) ≤
        (8/α)*(4*C*Real.sqrt (2*L*K*D))*r^(-η+α/4) := by
  obtain ⟨K,hK,hu⟩ := V.weighted_preimage
  refine ⟨K,hK,?_⟩
  filter_upwards [PairSegment.separation_scale hb hd hβ,self_mem_nhdsWithin] with r hg hr
  have hr' : 0 < r := hr
  intro G Z weights h H ε hε hw ρ hρ hρ' q hfin hq hj v hv t ht start N n i hn
  obtain ⟨hN,hexp⟩ := separation_horizon ha hr' hn
  let A := 4*C*Real.sqrt (2*L*K*D)
  let B := A*r^(-α/8)*r^(-η+α/2)
  calc
    _ ≤ ∑ _k ∈ Finset.range N, B := by
      apply Finset.sum_le_sum
      intro k hk
      let _ := V.pairEvolution_finite (V.symbolic_geometry h) q start k
      have hs := V.reachable_exceptional h hb hd hr' (by positivity)
        (hg ρ (r^(-β/2)) hρ hρ' (by positivity) le_rfl k) (reachable_evolution h hq start k)
      have hm (j : Bool) := V.pairEvolution_le (V.symbolic_geometry h) H ε j (hj j) start k
      simp only [← ENNReal.ofReal_mul hl] at hm
      refine (V.separated_cost h hw hr' hd (by positivity) hK.le
        (hu _ (H.measurable ε).ennreal_ofReal) hm hs hv hc he he' ht n (i k)).trans ?_
      have hx := hexp k (Finset.mem_range.mp hk) _ hε
      rw [show 2*(L*Real.exp (H.C*ε.val*k))*K*D =
        2*L*K*D * Real.exp (H.C*ε.val*k) by ring,Real.sqrt_mul (by positivity),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)
    _ ≤ (8/α)*r^(-α/8)*B := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hN (by unfold B A; positivity)
    _ = _ := by
      unfold B A
      rw [show -η+α/4 = -α/8 + (-α/8) + (-η+α/2) by ring,
        Real.rpow_add hr' (-α/8 + (-α/8)) _,Real.rpow_add hr' (-α/8) (-α/8)]
      ring

end
end Flows.Framework.YoungStructure.Realization
