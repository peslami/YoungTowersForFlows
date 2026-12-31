module

public import Flows.Framework.Cancellation.NearWindow

/-! # Small norm on the distinguished set at visits -/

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

/-- Lemma 6.5 (Small norm at visits for real profiles).
Fix the envelope discount before the tolerance. Near equality at
the end of the block forces a small restricted norm throughout
the block after the initial returns. -/
theorem small_visits (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H D c γ₁ b β α)
    (he : 0 < η) (he' : η < min γ₁ (1/2))
    (hc : 0 ≤ C) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ ξ : ℝ, 0 < ξ →
    ∃ start : ℕ, 1 ≤ start ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < 1/2 ∧
    ∀ N : ℕ, ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ {G : Boxes.Data X Y} {t δ : ℝ},
      Band T.B T.ν V.stableMeasure Z H.densities D c γ₁ b β α r G →
      ∀ ε : Ioc (0 : ℝ) H.δ, ε.val ≤ ε₀ → δ ≤ δ₀ →
      t ∈ Ioc (0 : ℝ) 1 →
      ∀ {v : X → ℝ → ℝ}, EntryEstimates T v γ C r →
      ∀ A : ℝ, 6 / (γ * (-Real.log T.lam)) ≤ A →
      ∀ k : ℕ, k+N ≤ ⌊Real.log (1/r)⌋₊ →
      let n := ⌈A * Real.log (1/r)⌉₊
      let B := V.symbolicBoxes G
      let W := fun j => V.entryDifference B v n j η t
      let M₀ := widthEnvelope θ (fun l => V.entryWidth (V.visitMeasure H ε) B v n l η) k
      r^(-η+δ) ≤ M₀ → (1-δ₁)*M₀ ≤ productHeight (V.visitMeasure H ε) (W (k+N)) →
      ∀ i : ℕ, k+start ≤ i → i ≤ k+N →
        productHeight ((V.visitMeasure H ε).restrict (Z ×ˢ univ)) (W i) ≤ ξ*M₀ := by
  obtain ⟨θ,hθ,hθ',hp⟩ := V.small_pair_gap H hD he he' hc hg hz
  refine ⟨θ,hθ,hθ',?_⟩
  intro ξ hξ
  have hη : η < 1 := (lt_min_iff.mp he').2.trans (by norm_num)
  obtain ⟨K,hK,hm⟩ := V.weighted_upper
  obtain ⟨Q,hQ,hq⟩ := V.weighted_preimage
  obtain ⟨J,hJ,hj⟩ := V.square_endpoints
  let L := max 1 D * J
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨m,hm₀,a,ξ₀,ha,ha',hξ₀,h₁,h₂,h₃⟩ :=
    average_choices he hη hD.upper.le hD.lower hK hL hξ
  obtain ⟨start,hs,δ₁,hδ,hδ',hp'⟩ := hp ξ₀ hξ₀
  refine ⟨start,hs,δ₁,hδ,hδ',?_⟩
  intro N
  obtain ⟨E,d,hE,hd,hpair⟩ := hp' N
  obtain ⟨ε₀,hε₀,hgr⟩ := visit_parameter H N hδ
  obtain ⟨d',hd',hwin⟩ := V.near_window (γ := γ) H hc he hη hD.width.1
  have hα := hD.decay
  have hu := uncovered_small hα hD.upper.le hQ.le hc η (show 0 < ξ/4/(m:ℝ) by positivity)
  refine ⟨min E ε₀,min d (min d' (α/4)),by positivity,by positivity,?_⟩
  filter_upwards [hpair,hwin,hu,average_window hD.width.2 m,
    witness_scale hD.width.1 hD.width.2 ha ha',self_mem_nhdsWithin]
    with r hpair' hwin' hu' hav hscale hr₀
  have hr : 0 < r := hr₀
  intro G t δ h ε hε hδ₀ ht v hv A hA k hN n B W M₀ hb hy i hsi hi
  have hG := h.geometry
  have hB := V.symbolic_geometry hG
  obtain ⟨hε₁,hε₂⟩ := le_min_iff.mp hε
  obtain ⟨hδ₂,hδ₃⟩ := le_min_iff.mp hδ₀
  have ht₀ := hwin' hB hv ε n (k+N) ht.1 (le_min_iff.mp hδ₃).1 hδ'.le hb hy
  obtain ⟨ρ,hdy,hρ,hρ',hρt⟩ := hscale t ht₀
  choose σ hw using fun P : G.boxes => h.triples ρ hdy hρ P.val P.property
  have hpairs := hpair' hG hw ε hε₁ hδ₂ hρ hρt ht hv A hA k hN hb hy i hsi hi
  let w := fun x => ENNReal.ofReal (H.w ε x)
  have hw₀ : Measurable w := (H.measurable ε).ennreal_ofReal
  let _ : IsFiniteMeasure (T.ν.withDensity w) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (H.integral ε).trans_lt ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure (V.weightedBase w) := V.visitMeasure_finite H ε
  have hmem : w ∈ H.densities := ⟨ε,rfl⟩
  have hn := (hj hG hD.measurable hw hw₀ hmem true)
  have hbound := V.distinguished_average hG hD.measurable hw hw₀ hv hc hr n
    (show 0 < i by omega) he hη.le ht.1 ht.2 hD.upper.le hD.lower ha hρ' hL.le
    hn hmem hK.le hQ (hm w hw₀) (hq w hw₀) hm₀ (hav t ht₀)
  have hM : 0 ≤ M₀ := le_trans (by positivity) hb
  have hwid : V.entryWidth (V.visitMeasure H ε) B v n i η ≤ 2*M₀ := by
    have hx := V.width_growth hB H ε hv hc hr n k (show i-k ≤ N by omega) he.le hη.le
    dsimp only at hx
    rw [Nat.add_sub_of_le (show k ≤ i by omega)] at hx
    exact hx.trans ((mul_le_mul_of_nonneg_left (widthEnvelope_self θ _ k)
      (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right
        ((hgr ε hε₂).trans (by linarith)) hM))
  exact hbound.trans (average_quarters hD.upper.le hD.lower ha hM hwid
    (hpairs false) (hpairs true) h₁ h₂ h₃
    (uncovered_quarter hm₀ (hu' δ (le_min_iff.mp hδ₃).2 M₀ hb)))

end
end Flows.Framework.YoungStructure.Realization
