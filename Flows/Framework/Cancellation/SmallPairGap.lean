module

public import Flows.Framework.Cancellation.NearPairs

/-! # Small pair differences at all visits in a block -/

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

open EndpointBounds

/-- For Lemma 6.5. Uniform pair comparison.
Fix the width discount before prescribing the error.
The same initial length and loss tolerance then work for
every longer block. Its length determines the permissible
visit parameter. Both ordered comparisons use the same
constants, uniformly over the witnesses. -/
theorem small_pair_gap (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H D c γ₁ b β α)
    (he : 0 < η) (he' : η < min γ₁ (1/2))
    (hc : 0 ≤ C) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ ξ : ℝ, 0 < ξ →
    ∃ start : ℕ, 1 ≤ start ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < 1/2 ∧
    ∀ N : ℕ, ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ {G : Boxes.Data X Y} {ρ t δ : ℝ}
      {σ : G.boxes → TripleMeasures X}
      (h : Geometry T.ν V.stableMeasure Z H.densities D α r G)
      (hw : ∀ P : G.boxes, Witness T.B T.ν V.stableMeasure Z H.densities G P.val
        D c γ₁ b β r ρ (σ P)),
      ∀ ε : Ioc (0 : ℝ) H.δ, ε.val ≤ ε₀ → δ ≤ δ₀ →
      ρ ∈ Icc (r^(1+β)) (r^(1-β)) → ρ ≤ t → t ∈ Ioc (0 : ℝ) 1 →
      ∀ {v : X → ℝ → ℝ}, EntryEstimates T v γ C r →
      ∀ A : ℝ, 6 / (γ * (-Real.log T.lam)) ≤ A →
      ∀ k : ℕ, k+N ≤ ⌊Real.log (1/r)⌋₊ →
      let w := fun x => ENNReal.ofReal (H.w ε x)
      let π₀ := V.witnessMeasure h hD.measurable hw w
      let n := ⌈A * Real.log (1/r)⌉₊
      let B := V.symbolicBoxes G
      let W := fun j => V.entryDifference B v n j η t
      let M₀ := widthEnvelope θ (fun l => V.entryWidth (V.visitMeasure H ε) B v n l η) k
      r^(-η+δ) ≤ M₀ → (1-δ₁)*M₀ ≤ productHeight (V.visitMeasure H ε) (W (k+N)) →
      ∀ i : ℕ, k+start ≤ i → i ≤ k+N → ∀ j : Bool,
        productHeight π₀ (pairGap (W i) ∘ initialPair j) ≤ ξ*M₀ := by
  obtain ⟨E,θ,κ,Δ,K,L,hE,hθ,hθ',hκ,hκ',hΔ,hK,hL,hp⟩ :=
    V.near_pairs H hD he he' hc hg hz
  refine ⟨θ,hθ,hθ',?_⟩
  intro ξ hξ
  obtain ⟨start,hs,δ₁,hδ,hδ',htol⟩ := pair_tolerance hκ hκ' hK L hξ
  refine ⟨start,hs,δ₁,hδ,hδ',?_⟩
  intro N
  obtain ⟨ε₀,hε₀,hgr⟩ := visit_parameter H N hδ
  have hη : η < 1 := (lt_min_iff.mp he').2.trans (by norm_num)
  have hβ := hD.width.1
  have hx := sub_pos.mpr hη
  have hu : 0 < β/2 * min η (1-η) := by positivity
  obtain ⟨δ₀,hd,hd'⟩ := exists_between (lt_min hΔ hu)
  have hrel := V.entry_relevant (ν := T.ν) (μ := V.E.m.snd) (Z := Z)
    (weights := H.densities) (γ := γ) hc (Real.sqrt_nonneg H.C) he hη hβ (lt_min_iff.mp hd').2
  have hpow := power_gap (K/ξ) (show -η+δ₀ < -η+Δ by linarith [(lt_min_iff.mp hd').1])
  refine ⟨min E ε₀,δ₀,by positivity,hd,?_⟩
  filter_upwards [hp,hrel,hpow,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
    with r hp' hr hpow' hr₀ hr₁
  have hr' : 0 < r := hr₀
  have hr'' : r ≤ 1 := (show r < 1 from hr₁).le
  intro G ρ t δ σ h hw ε hε hδ₀ hρ ht ht' v hv A hA k hN w π₀ n B W M₀ hm hy i hsi hi j
  have hM : r^(-η+δ₀) ≤ M₀ :=
    (Real.rpow_le_rpow_of_exponent_ge hr' hr'' (add_le_add le_rfl hδ₀)).trans hm
  have hM₀ : 0 ≤ M₀ := le_trans (by positivity) hM
  have hmass : Real.sqrt ((V.visitMeasure H ε).real univ) ≤ Real.sqrt H.C :=
    Real.sqrt_le_sqrt (V.weightedBase_visit H ⟨ε,rfl⟩).2
  have ht₀ := hr (V.symbolic_geometry h) hv hmass n (k+N) t ht'.1
    ((mul_le_mul (by linarith : (1:ℝ)/2 ≤ 1-δ₁) hM (by positivity) (by linarith)).trans hy)
  have hq := hp' h hw ε (le_min_iff.mp hε).1 hρ ht ⟨ht₀.1,ht₀.2⟩ hv A hA k N start i hsi hi hN
    hδ hδ' (hgr ε (le_min_iff.mp hε).2) hy j
  have hsmall : K*r^(-η+Δ) ≤ ξ/2*M₀ := by
    have hx' := hpow'.le.trans (mul_le_mul_of_nonneg_left hM (by norm_num))
    rw [div_mul_eq_mul_div] at hx'
    linarith [(div_le_iff₀ hξ).mp hx']
  exact hq.trans ((add_le_add (mul_le_mul_of_nonneg_right htol hM₀) hsmall).trans_eq (by ring))

end
end Flows.Framework.YoungStructure.Realization
