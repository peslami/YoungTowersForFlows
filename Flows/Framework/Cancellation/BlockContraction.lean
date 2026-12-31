module

public import Flows.Framework.Cancellation.VisitProfile
public import Flows.Framework.Cancellation.BlockParameters

/-! # Contraction of the discounted widths over a block -/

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


/-- For Proposition 6.6. Uniform block contraction.
Choose the visit weight and block length before the outer
scale. The same contraction factor works for every block
whose initial envelope exceeds the threshold. -/
theorem block_contraction (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H D c γ₁ b β α)
    (he : 0 < η) (he' : η < min γ₁ (1/2))
    (hc : 0 ≤ C) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ θ q d : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < d ∧
    ∃ ε : Ioc (0 : ℝ) H.δ, ∃ N : ℕ, 1 ≤ N ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ {G : Boxes.Data X Y} {δ : ℝ},
      Band T.B T.ν V.stableMeasure Z H.densities D c γ₁ b β α r G →
      δ ≤ d → ∀ {v : X → ℝ → ℝ}, EntryEstimates T v γ C r →
      ∀ A : ℝ, 6 / (γ * (-Real.log T.lam)) ≤ A →
      ∀ k : ℕ, k+N ≤ ⌊Real.log (1/r)⌋₊ →
      let n := ⌈A * Real.log (1/r)⌉₊
      let B := V.symbolicBoxes G
      let M₀ := widthEnvelope θ (fun l => V.entryWidth (V.visitMeasure H ε) B v n l η)
      M₀ (k+N) ≤ 2*M₀ k ∧ (r^(-η+δ) ≤ M₀ k → M₀ (k+N) ≤ q*M₀ k) := by
  have hη : η ≤ 1 := (lt_min_iff.mp he').2.le.trans (by norm_num)
  have hC := H.upper_pos
  obtain ⟨θ,hθ,hθ',hsmall⟩ := V.small_visits H hD he he' hc hg hz
  obtain ⟨ξ,d₀,hξ,hd₀,herr⟩ := visit_tolerance hC H.decay_pos
  obtain ⟨start,hs,δ₁,hδ,hδ',hs'⟩ := hsmall ξ hξ
  let u := min δ₁ d₀
  have hu : 0 < u := lt_min hδ hd₀
  have hu' : u < 1/2 := lt_of_le_of_lt (min_le_left _ _) hδ'
  obtain ⟨N,hN,E,hE,hbr⟩ := block_bracket hC H.decay_pos start
  obtain ⟨E',d,hE',hd,hwin⟩ := hs' N
  obtain ⟨ε,hε,hgr,hdisc⟩ := block_visit_parameter H hθ hθ' hu (lt_min hE hE') N
  have hε₀ := ε.property.1
  obtain ⟨hb,hb',hcost⟩ := hbr ε.val hε₀ (le_min_iff.mp hε).1
  have hq := (block_factor hu hu' hb hb').2
  obtain ⟨hp,hp'⟩ := envelope_factor hθ (Real.one_le_exp (by positivity)) hq hdisc
  refine ⟨θ,_,d,hθ,hθ',hp,hp',hd,ε,N,by omega,?_⟩
  filter_upwards [hwin,self_mem_nhdsWithin] with r hw hr₀
  have hr : 0 < r := hr₀
  intro G δ h hδ₀ v hv A hA k hk n B M₀
  have hB := V.symbolic_geometry h.geometry
  have hpos := V.width_nonneg hB H ε hv hc hr n k he.le hη
  have hM : 0 ≤ M₀ k := hpos.trans (widthEnvelope_self θ
    (fun l => V.entryWidth (V.visitMeasure H ε) B v n l η) k)
  have hprev := V.visit_envelope_growth hB H ε hv hc hr n k
    (show N-1 ≤ N by omega) he.le hη hθ.le hθ'.le
  refine ⟨(V.visit_envelope_growth hB H ε hv hc hr n k (le_refl N) he.le hη hθ.le hθ'.le).trans
    (mul_le_mul_of_nonneg_right (hgr.trans (by linarith)) hM),?_⟩
  intro hlarge
  refine envelope_last_step hθ hpos (by omega : 0 < N) ?_ hprev
  let _ : Nonempty (Ioc (0 : ℝ) 1) := ⟨⟨1,one_pos,le_rfl⟩⟩
  apply ciSup_le
  intro t
  refine block_factor_bound hb (Real.sqrt_nonneg _) hM ?_
  intro hy
  have hy' := (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left δ₁ d₀) 1) hM).trans hy
  have hx := hw h ε (le_min_iff.mp hε).2 hδ₀ t.property hv A hA k hk hlarge hy'
  have hend := V.visit_end hB H ε hD.measurable hv hc hr n k N hN.le (by omega)
    he.le hη t.property hu hu' hgr hy hx
  exact hend.trans (mul_le_mul_of_nonneg_right (hcost _ (herr u (min_le_right _ _))) (sq_nonneg _))

end
end Flows.Framework.YoungStructure.Realization
