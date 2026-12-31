module

public import Flows.Framework.Cancellation.RecentGap

/-! # Pair comparison under near equality of the width -/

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

/-- Comparison with explicit errors.
The earlier returns give geometric decay and a power
saving. The recent returns contribute the square root of
the tolerance times the length of the initial block. -/
theorem near_pairs (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H D c γ₁ b β α)
    (he : 0 < η) (he' : η < min γ₁ (1/2))
    (hc : 0 ≤ C) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ ε₀ θ κ Δ K L : ℝ, 0 < ε₀ ∧ 0 < θ ∧ θ < 1 ∧ 0 < κ ∧ κ < 1 ∧
      0 < Δ ∧ 0 < K ∧ 0 < L ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ {G : Boxes.Data X Y} {ρ t δ : ℝ}
      {σ : G.boxes → TripleMeasures X}
      (h : Geometry T.ν V.stableMeasure Z H.densities D α r G)
      (hw : ∀ P : G.boxes, Witness T.B T.ν V.stableMeasure Z H.densities G P.val
        D c γ₁ b β r ρ (σ P)),
      ∀ ε : Ioc (0 : ℝ) H.δ, ε.val ≤ ε₀ →
      ρ ∈ Icc (r^(1+β)) (r^(1-β)) → ρ ≤ t →
      t ∈ Icc (r^(1+β/2)) (r^(1-β/2)) →
      ∀ {v : X → ℝ → ℝ}, EntryEstimates T v γ C r →
      ∀ A : ℝ, 6 / (γ * (-Real.log T.lam)) ≤ A →
      ∀ k N start i : ℕ, k+start ≤ i → i ≤ k+N → k+N ≤ ⌊Real.log (1/r)⌋₊ →
      0 < δ → δ < 1/2 → Real.exp (H.C*ε.val*N) ≤ 1+δ →
      let w := fun x => ENNReal.ofReal (H.w ε x)
      let π₀ := V.witnessMeasure h hD.measurable hw w
      let n := ⌈A * Real.log (1/r)⌉₊
      let B := V.symbolicBoxes G
      let W := fun j => V.entryDifference B v n j η t
      let M₀ := widthEnvelope θ (fun l => V.entryWidth (V.visitMeasure H ε) B v n l η) k
      (1-δ)*M₀ ≤ productHeight (V.visitMeasure H ε) (W (k+N)) →
      ∀ j : Bool, productHeight π₀ (pairGap (W i) ∘ initialPair j) ≤
        (2*K*κ^start + start * (2*Real.sqrt (2*L)*Real.sqrt (5*δ))) * M₀ +
          K*r^(-η+Δ) := by
  obtain ⟨ε₀,θ,κ,Δ,K,hε,hθ,hθ',hκ,hκ',hΔ,hK,hs⟩ := V.earlier_returns H hD he he' hc hg hz
  obtain ⟨L,hL,hinput⟩ := V.pairInput_witness hD.upper.le
  have hη : η ≤ 1 := (lt_min_iff.mp he').2.le.trans (by norm_num)
  refine ⟨ε₀,θ,κ,Δ,K,L,hε,hθ,hθ',hκ,hκ',hΔ,hK,hL,?_⟩
  filter_upwards [hs,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r hr hr₀ hr₁
  have hr' : 0 < r := hr₀
  have hr'' : r ≤ 1 := (show r < 1 from hr₁).le
  intro G ρ t δ σ h hw ε hε' hρ ht hu v hv A hA k N start i hsi hi hN hd hd' hgr w π₀ n B W M₀ hy j
  have hm : Measurable w := (H.measurable ε).ennreal_ofReal
  let _ : IsFiniteMeasure (T.ν.withDensity w) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (H.integral ε).trans_lt ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure π₀ := V.witness_finite h hD.measurable hw hm
  have hρ₀ : 0 ≤ ρ := le_trans (by positivity) hρ.1
  have ht' : t ≤ 1 := hu.2.trans (Real.rpow_le_one hr'.le hr'' (by linarith [hD.width.2]))
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) hu.1
  have hq := hinput h hD.measurable hw hm ⟨ε,rfl⟩ hρ₀ j
  have hn (l : Bool) : π₀.map (pairEndpoint l ∘ initialPair j) ≤
      ENNReal.ofReal L • V.visitMeasure H ε := by
    have hx := hq.endpoints univ l
    rw [Measure.restrict_univ,Measure.map_map (measurable_pairEndpoint l) hq.measurable] at hx
    exact hx
  have hB := V.symbolic_geometry h
  have hx := V.recent_bound hB H ε hv hc hr' n k N he.le hη ⟨ht₀,ht'⟩
    hd hd' hgr hy hq.measurable hL.le hn hsi hi
  have hu' := hr h hw ε hε' hρ ht hu hv A hA start i (by omega) (hi.trans hN) j
  let widths := fun l => V.entryWidth (V.visitMeasure H ε) B v n l η
  have hM : 0 ≤ M₀ := (V.width_nonneg hB H ε hv hc hr' n k he.le hη).trans
    (widthEnvelope_self θ widths k)
  have hf := V.visit_envelope_growth hB H ε hv hc hr' n k (show i-k ≤ N by omega)
    he.le hη hθ.le hθ'.le
  rw [show k+(i-k) = i by omega] at hf
  have hf' : widthEnvelope θ widths i ≤ 2*M₀ :=
    hf.trans (mul_le_mul_of_nonneg_right (hgr.trans (by linarith)) hM)
  refine hx.trans ((add_le_add (hu'.trans (add_le_add
    (mul_le_mul_of_nonneg_left hf' (by positivity)) le_rfl)) le_rfl).trans_eq ?_)
  ring

/-- Choice of the initial block and tolerance.
Choose the block first to control the earlier returns.
Only then make the loss tolerance small. -/
theorem pair_tolerance {κ ξ : ℝ} (hk : 0 < κ) (hk' : κ < 1)
    (hK : 0 < K) (L : ℝ) (hξ : 0 < ξ) :
    ∃ start : ℕ, 1 ≤ start ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      2*K*κ^start + start * (2*Real.sqrt (2*L)*Real.sqrt (5*δ)) ≤ ξ/2 := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < ξ/(4*K) by positivity) hk'
  have hh : 2*K*κ^(n+1) < ξ/2 := by
    have ht := (lt_div_iff₀ (by positivity : 0 < 4*K)).mp hn
    have hp := pow_le_pow_of_le_one hk.le hk'.le (Nat.le_succ n)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp (by positivity)) (by linarith)
  let f := fun δ : ℝ => 2*K*κ^(n+1) + ((n+1 : ℕ) : ℝ) * (2*Real.sqrt (2*L)*Real.sqrt (5*δ))
  have hc : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < ξ/2 := by simpa [f] using hh
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < 1/2 ∧ f δ ≤ ξ/2 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
      (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually (gt_mem_nhds h₀)]
      with δ hd hd' hu
    exact ⟨hd,hd',(show f δ < ξ/2 from hu).le⟩
  exact ⟨n+1,by omega,he.exists⟩

end
end Flows.Framework.YoungStructure.Realization
