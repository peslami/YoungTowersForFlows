module

public import Flows.Framework.Cancellation.GapCut

/-! # Earlier returns on a common unstable plaque -/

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

/-- Uniform estimate for initial comparisons.
Combine the terminal estimate, the stopping sum and the
discounted replacement sum on retained pairs, then add
the strict upper tail. All constants precede the choice
of the scale, visit exponent and initial depth. -/
theorem earlier_gap (H : Visits.Family T.F Z T.ν)
    (hb : b < 1) (hd : 0 ≤ D) (hβ : 0 < β) (hβ' : β ≤ 1/4)
    (hα : 0 < α) (hl : 0 ≤ L) (he : 0 < η) (he' : η ≤ 1) (hγ : η < γ₁)
    (hc : 0 ≤ C) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ δ θ κ K J : ℝ, 0 < δ ∧ 0 < θ ∧ θ < 1 ∧ 0 < κ ∧ κ < 1 ∧ 0 ≤ K ∧ 0 ≤ J ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ {G : Boxes.Data X Y} {ρ t : ℝ}
      {π₀ : Measure Ω} [IsFiniteMeasure π₀] {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ},
      Geometry T.ν V.stableMeasure Z H.densities D α r G →
      ∀ ε : Ioc (0 : ℝ) H.δ, ε.val ≤ δ →
      0 ≤ ρ → ρ ≤ r^(1-β) → ρ ≤ t → r^(1+β/2) ≤ t → t ≤ 1 →
      V.PairInput G D b β r ρ L γ₁ (V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))) π₀ p Λ →
      ∀ {v : X → ℝ → ℝ}, EntryEstimates T v γ C r →
      ∀ A : ℝ, 6 / (γ * (-Real.log T.lam)) ≤ A →
      ∀ start i : ℕ, start ≤ i → (i : ℝ) ≤ Real.log (1/r) →
      let m := V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))
      let n := ⌈A * Real.log (1/r)⌉₊
      let B := V.symbolicBoxes G
      let W := V.entryDifference B v n (i-start) η t
      productHeight π₀ (pairGap (V.transported W start) ∘ p) ≤
        K * κ^start * widthEnvelope θ (fun j => V.entryWidth m B v n j η) i +
          J * r^(-η+min 1 (min (β*γ₁/2) (α/4))) := by
  obtain ⟨δ,θ,κ,K,hδ,hθ,hθ',hκ,hκ',hK,hw⟩ :=
    V.replacement_sum (Ω := Ω) hb hd hβ hl he he' hγ
  obtain ⟨M₀,hM,hs⟩ := V.separation_sum (γ := γ) hb hd hα hβ hc hl he.le he'
  have hH := H.upper_pos
  let Q := Real.sqrt (L * H.C)
  let J := (8/α)*(4*C*Real.sqrt (2*L*M₀*D))
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨min δ (α/4)/H.C,θ,κ,K,4*C*Q+Q+J,by positivity,hθ,hθ',hκ,hκ',hK,
    by positivity,?_⟩
  filter_upwards [hs,V.terminal_gap (Z := Z) (weights := H.densities) hc hg hz hβ' he.le he',
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
    with r hsep hterm hr hr'
  have hr₀ : 0 < r := hr
  have hr₁ : r ≤ 1 := (show r < 1 from hr').le
  intro G ρ t π₀ hfin p Λ h ε hε hρ hρ' ht hu hu' hi v hv A hA start i hsi hil m n B W
  have hε' : H.C*ε.val ≤ min δ (α/4) := by
    rw [mul_comm]
    exact (le_div_iff₀ hH).mp hε
  have hm := V.weightedBase_visit H (show (fun x => ENNReal.ofReal (H.w ε x)) ∈
    H.densities from ⟨ε,rfl⟩)
  let _ : IsFiniteMeasure m := hm.1
  let S := {z | Λ z ≤ r^(-β/2)}
  have hS : MeasurableSet S := measurableSet_le hi.factor measurable_const
  let q := (π₀.restrict S).map p
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) hu
  have hg' := V.symbolic_geometry h
  have h₁ := V.gap_cut (π₀ := π₀) hg' hv hc hr₀ he.le he' ht₀ n (i-start) start
    hi.measurable hi.factor (r^(-β/2))
  have h₂ := V.large_factor_cost (m := m) hg' hv hc hr₀ hr₁ he.le he' ht₀ n (i-start)
    start hi.measurable hl hβ hi.tail
  have h₃ := V.iterated_gap (q := q) hg' hv hc hr₀ n η ht₀ hsi
  have h₄ := hterm hg' hv A hA t hu start i q
  have h₅ := hsep h H ε (le_min_iff.mp hε').2 ⟨ε,rfl⟩ hρ hρ'
    (hi.tests S hS _ (fun _ hz => hz)) (hi.endpoints S) hv t ht₀ start i n (fun k => i-k) hil
  have h₆ := hw h H ε (le_min_iff.mp hε').1 hr₀ hρ ht hu hu' hi hv hc start i n hsi hil
    S hS (show 0 < r^(-β/2) by positivity) (fun _ hz => hz)
  have hL : L*m.real univ ≤ L*H.C := mul_le_mul_of_nonneg_left hm.2 hl
  have hq : Real.sqrt (q.real univ) ≤ Q :=
    Real.sqrt_le_sqrt ((V.input_mass (m := m) hi hl S).trans hL)
  have hlarge := h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL) (by positivity : 0 ≤ 4*C))
    (by positivity))
  have hend := h₄.trans (mul_le_mul_of_nonneg_right hq (sq_nonneg r))
  refine h₁.trans ((add_le_add hlarge (h₃.trans (add_le_add (add_le_add hend h₅) h₆))).trans ?_)
  have hp := gap_power (β := β) (γ₁ := γ₁) (α := α) (show 0 ≤ 4*C*Q by positivity)
    hQ hJ he.le hr₀ hr₁
  rw [← add_assoc,add_comm _ (_ * κ^start * _)]
  exact add_le_add le_rfl hp

open EndpointBounds

/-- Lemma 6.4 (Pairs in the earlier returns).
For either ordered pair of the witness measure, the
transported difference is controlled by the discounted
width envelope and a power saving. The bound applies
uniformly to every choice of witnesses in the band. -/
theorem earlier_returns (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H D c γ₁ b β α)
    (he : 0 < η) (he' : η < min γ₁ (1/2))
    (hc : 0 ≤ C) (hg : 0 < γ) (hz : γ ≤ T.ζ) :
    ∃ ε₀ θ κ δ K : ℝ, 0 < ε₀ ∧ 0 < θ ∧ θ < 1 ∧ 0 < κ ∧ κ < 1 ∧ 0 < δ ∧ 0 < K ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ {G : Boxes.Data X Y} {ρ t : ℝ}
      {σ : G.boxes → TripleMeasures X}
      (h : Geometry T.ν V.stableMeasure Z H.densities D α r G)
      (hw : ∀ P : G.boxes, Witness T.B T.ν V.stableMeasure Z H.densities G P.val
        D c γ₁ b β r ρ (σ P)),
      ∀ ε : Ioc (0 : ℝ) H.δ, ε.val ≤ ε₀ →
      ρ ∈ Icc (r^(1+β)) (r^(1-β)) → ρ ≤ t →
      t ∈ Icc (r^(1+β/2)) (r^(1-β/2)) →
      ∀ {v : X → ℝ → ℝ}, EntryEstimates T v γ C r →
      ∀ A : ℝ, 6 / (γ * (-Real.log T.lam)) ≤ A →
      ∀ start i : ℕ, start ≤ i → i ≤ ⌊Real.log (1/r)⌋₊ → ∀ j : Bool,
      let w := fun x => ENNReal.ofReal (H.w ε x)
      let π₀ := V.witnessMeasure h hD.measurable hw w
      let n := ⌈A * Real.log (1/r)⌉₊
      let B := V.symbolicBoxes G
      let W := V.entryDifference B v n (i-start) η t
      let widths := fun l => V.entryWidth (V.weightedBase w) B v n l η
      productHeight π₀ (pairGap (V.transported W start) ∘ initialPair j) ≤
        K * κ^start * widthEnvelope θ widths i + K * r^(-η+δ) := by
  obtain ⟨L,hL,hinput⟩ := V.pairInput_witness hD.upper.le
  have hη : η ≤ 1 := (lt_min_iff.mp he').2.le.trans (by norm_num)
  obtain ⟨ε₀,θ,κ,K,J,hε,hθ,hθ',hκ,hκ',hK,hJ,hs⟩ :=
    V.earlier_gap (Ω := (X × Triple X) × (ℕ → ι)) H hD.factor hD.upper.le hD.width.1
      hD.width.2.le hD.decay hL.le he hη (lt_min_iff.mp he').1 hc hg hz
  have hβ := hD.width.1
  have hα := hD.decay
  have hγ := hD.tail
  refine ⟨ε₀,θ,κ,min 1 (min (β*γ₁/2) (α/4)),K+J+1,hε,hθ,hθ',hκ,hκ',
    by positivity,by positivity,?_⟩
  filter_upwards [hs,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r hr hr₀ hr₁
  have hr' : 0 < r := hr₀
  have hr'' : r ≤ 1 := (show r < 1 from hr₁).le
  intro G ρ t σ h hw ε hε' hρ ht hu v hv A hA start i hsi hi j w π₀ n B W widths
  have hm : Measurable w := (H.measurable ε).ennreal_ofReal
  let _ : IsFiniteMeasure (T.ν.withDensity w) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (H.integral ε).trans_lt ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure π₀ := V.witness_finite h hD.measurable hw hm
  have hd : w ∈ H.densities := ⟨ε,rfl⟩
  let _ := (V.weightedBase_visit H hd).1
  have hρ₀ : 0 ≤ ρ := le_trans (by positivity) hρ.1
  have ht' : t ≤ 1 := hu.2.trans (Real.rpow_le_one hr'.le hr'' (by linarith [hD.width.2]))
  have hil := (Nat.cast_le.mpr hi).trans (Nat.floor_le
    (Real.log_nonneg ((one_le_div hr').mpr hr'')))
  have hq := hinput h hD.measurable hw hm hd hρ₀ j
  have hx := hr h ε hε' hρ₀ hρ.2 ht hu.1 ht' hq hv A hA start i hsi hil
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) hu.1
  have hw₀ : 0 ≤ widths i := (Real.sqrt_nonneg _).trans
    (((V.entryWidth_bounds (m := V.weightedBase w) (V.symbolic_geometry h) hv hc hr'
      he.le hη n i).2 t ⟨ht₀,ht'⟩).2)
  have hbar := hw₀.trans (widthEnvelope_self θ widths i)
  exact hx.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith : K ≤ K+J+1) (by positivity)) hbar)
    (mul_le_mul_of_nonneg_right (by linarith : J ≤ K+J+1) (by positivity)))

end
end Flows.Framework.YoungStructure.Realization
