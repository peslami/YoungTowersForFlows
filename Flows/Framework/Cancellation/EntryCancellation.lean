module

public import Flows.Framework.Cancellation.BlockTime
public import Flows.Framework.Cancellation.CancellationEntry
public import Flows.Framework.Decay.WindowDecay

/-! # Cancellation of positive-index entries -/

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


/-- Proposition 6.6 (Cancellation for real profiles).
At each small admissible width one return count works for all
unit amplitudes and all representations of that width. -/
theorem entry_cancellation (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H D c γ₁ b β α)
    (hw : w.Reference) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∃ l : ℕ, r = (1/2:ℝ)^l) →
      ∃ n : ℕ, 1 ≤ n ∧ (n:ℝ) ≤ K*Real.log (1/r) ∧
        ∀ Q : ℝ, 0 ≤ Q → ∀ j : ℕ, 1 ≤ j → dyadicWidth Q j = r →
        ∀ u : Profile X Y, u.Amplitude γ 1 →
          productHeight T.ν (V.stableTransfer n (T.entry u w Q j)) ≤ K*r^δ := by
  obtain ⟨C,hC,hentry⟩ := cancellation_entry T hw
  have hc := zero_le_one.trans hC
  obtain ⟨η,he,he'⟩ := exists_between (lt_min hD.tail (show (0:ℝ) < 1/2 by norm_num))
  have hη : η < 1 := (lt_min_iff.mp he').2.trans (by norm_num)
  obtain ⟨ε,N,_,δ,K,hδ,hδη,hK,hwidth⟩ := V.last_width H hD he he' hc hg hz
  let A := max 1 (6 / (γ * (-Real.log T.lam)))
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  let L := 2*(2*Real.sqrt H.C+K)
  obtain ⟨d,hd,hband⟩ := hD.bands
  refine ⟨max (A+2) L,δ/2,by positivity,by positivity,?_⟩
  filter_upwards [hwidth,block_time hA N,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hd (zero_lt_one : (0:ℝ) < 1)))]
    with r hx ht hr₀ hr₁
  have hr : 0 < r := hr₀
  obtain ⟨hrd,hr'⟩ := lt_min_iff.mp (show r < min d 1 from hr₁)
  intro hdy
  obtain ⟨G,hG⟩ := hband r hr hrd hdy
  let n := ⌈A * Real.log (1/r)⌉₊
  let i := N*(⌊Real.log (1/r)⌋₊ / N)
  have hlog := (Real.log_pos ((one_lt_div hr).mpr hr')).le
  refine ⟨n+i,ht.1,ht.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog),?_⟩
  intro Q hQ j hj heq u hu
  subst r
  have hv := hentry γ hg hz u hu Q hQ j
  have hm := hx hG hv A (le_max_right _ _)
  exact (V.cancellation_of_width (V.symbolic_geometry hG.geometry) H ε hu hj hv hc
    hδ hδη hη hr'.le hK.le n i hm).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Common initial scale.
The same lower bound on the initial scale parameter works at
every positive index. -/
theorem cancellation_scale (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H D c γ₁ b β α)
    (hw : w.Reference) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ K δ Q₀ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ Q ≥ Q₀, AdmissibleScale Q →
      ∀ j : ℕ, 1 ≤ j → let q := Q+j*Real.log 2
      ∃ n : ℕ, 1 ≤ n ∧ (n:ℝ) ≤ K*q ∧ ∀ u : Profile X Y, u.Amplitude γ 1 →
        productHeight T.ν (V.stableTransfer n (T.entry u w Q j)) ≤ K*Real.exp (-δ*q) := by
  obtain ⟨K,δ,hK,hδ,hc⟩ := V.entry_cancellation H hD hw hg hz
  obtain ⟨Q₀,hQ₀⟩ := dyadicWidth_eventually hc
  refine ⟨K,δ,Q₀,hK,hδ,?_⟩
  intro Q hQ ha j hj q
  obtain ⟨l,hl⟩ := ha.width
  obtain ⟨n,hn,ht,hu⟩ := hQ₀ Q hQ j ⟨j+l,by rw [one_div,hl]⟩
  rw [dyadicWidth_exp,one_div,Real.log_inv,Real.log_exp,neg_neg] at ht
  refine ⟨n,hn,ht,fun u h => (hu Q (by linarith [ha.1]) j hj rfl u h).trans_eq ?_⟩
  rw [dyadicWidth_exp,← Real.exp_mul,neg_mul,neg_mul,mul_comm δ]

end
end Flows.Framework.YoungStructure.Realization
