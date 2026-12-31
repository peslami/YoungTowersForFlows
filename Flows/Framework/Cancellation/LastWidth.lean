module

public import Flows.Framework.Cancellation.BlockContraction
public import Flows.Framework.Cancellation.BlockPower

/-! # Power decay of the entry width -/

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



/-- Initial envelope.
Only the initial width enters the envelope at zero. -/
theorem initial_width (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hv : EntryEstimates T v γ C r) (hc : 0 ≤ C) (hr : 0 < r)
    (he : 0 ≤ η) (he' : η ≤ 1) (n : ℕ) (θ : ℝ) :
    widthEnvelope θ (fun l => V.entryWidth (V.visitMeasure H ε) B v n l η) 0 ≤
      (Real.sqrt H.C * (2*C))*r^(-η) := by
  have hm := Real.sqrt_le_sqrt (V.weightedBase_visit H ⟨ε,rfl⟩).2
  have hx := (V.entryWidth_bounds (m := V.visitMeasure H ε) h hv hc hr he he' n 0).1
  apply Finset.sup'_le
  intro j hj
  have : j = 0 := by have := Finset.mem_range.mp hj; omega
  subst j
  simp only [Nat.sub_zero,pow_zero,one_mul]
  rw [mul_assoc]
  exact hx.trans (mul_le_mul_of_nonneg_right hm (by positivity))

/-- Width at the last complete block.
The return index is common to all input profiles. The exponent
can be chosen strictly between zero and the width exponent. -/
theorem last_width (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H D c γ₁ b β α)
    (he : 0 < η) (he' : η < min γ₁ (1/2))
    (hc : 0 ≤ C) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ ε : Ioc (0 : ℝ) H.δ, ∃ N : ℕ, 1 ≤ N ∧ ∃ δ K : ℝ, 0 < δ ∧ δ < η ∧ 0 < K ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ {G : Boxes.Data X Y},
      Band T.B T.ν V.stableMeasure Z H.densities D c γ₁ b β α r G →
      ∀ {v : X → ℝ → ℝ}, EntryEstimates T v γ C r →
      ∀ A : ℝ, 6 / (γ * (-Real.log T.lam)) ≤ A →
      let n := ⌈A * Real.log (1/r)⌉₊
      let i := N*(⌊Real.log (1/r)⌋₊ / N)
      V.entryWidth (V.visitMeasure H ε) (V.symbolicBoxes G) v n i η ≤ K*r^(-η+δ) := by
  obtain ⟨θ,q,d,_,_,hq,hq',hd,ε,N,hN,hstep⟩ :=
    V.block_contraction H hD he he' hc hg hz
  have hn : 0 < N := hN
  have hlog := neg_pos.mpr (Real.log_neg hq hq')
  obtain ⟨δ,hδ,hδ'⟩ := exists_between
    (lt_min (lt_min hd he) (show 0 < -Real.log q/(2*N) by positivity))
  obtain ⟨hd',hpow⟩ := lt_min_iff.mp hδ'
  let K := Real.sqrt H.C * (2*C)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨ε,N,hN,δ,max K 2,hδ,(lt_min_iff.mp hd').2,by positivity,?_⟩
  filter_upwards [hstep,block_power hn hq hq' (by norm_num : (1:ℝ) ≤ 2) hK η hδ hpow,
    self_mem_nhdsWithin] with r hs hp hr₀
  have hr : 0 < r := hr₀
  intro G h v hv A hA n i
  let U := fun l => V.entryWidth (V.visitMeasure H ε) (V.symbolicBoxes G) v n l η
  have hb := hs h (lt_min_iff.mp hd').1.le hv A hA
  have hη : η ≤ 1 := (lt_min_iff.mp he').2.le.trans (by norm_num)
  have hi := V.initial_width (V.symbolic_geometry h.geometry) H ε hv hc hr he.le hη n θ
  exact (widthEnvelope_self θ U i).trans
    (hp (widthEnvelope θ U) hi (fun k hk => (hb k hk).1) (fun k hk => (hb k hk).2))

end
end Flows.Framework.YoungStructure.Realization
