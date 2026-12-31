module

public import Flows.Framework.Cancellation.PartnerOffset

/-! # Cost of a change of partner on a single factor band -/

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

variable {m : Measure (X × (ℕ → ι))} [IsFiniteMeasure m]

/-- Second endpoint after a replacement.
Keep the old and new pasts available for measuring the
offset while evaluating the profile after the inverse return. -/
def partnerPoint (T : YoungStructure ψ X Y ι) :=
  pairEndpoint true ∘ pairBack T ∘ replacedPair

/-- Measurability of the new endpoint.
Each of the three maps is measurable. -/
theorem measurable_partnerPoint (T : YoungStructure ψ X Y ι) : Measurable (partnerPoint T) :=
  (measurable_pairEndpoint true).comp ((measurable_pairBack T).comp measurable_replacedPair)

/-- Next endpoint measure.
After the initial block this projection of the joint measure
is the second marginal at the next depth. -/
theorem partnerPoint_map (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (q : Measure ((X × X) × (ℕ → ι))) {start k : ℕ} (hk : start ≤ k) :
    ((V.pairEvolution h q start k).compProd (V.pairKernel h)).map (partnerPoint T) =
      (V.pairEvolution h q start (k+1)).map (pairEndpoint true) := by
  rw [pairEvolution,ite_eq_right (not_lt.mpr hk),
    Measure.map_map (measurable_pairBack T) measurable_replacedPair,
    Measure.map_map (measurable_pairEndpoint true)
      ((measurable_pairBack T).comp measurable_replacedPair)]
  rfl

/-- Height error at the second endpoint.
The common translation disappears from the squared integral. -/
def partnerEnergy (U : X × (ℕ → ι) → ℝ → ℝ)
    (z : ((X × X) × (ℕ → ι)) × (ℕ → ι)) :=
  shiftEnergy (U (partnerPoint T z)) (V.partnerOffset z)

/-- Shift estimate on a full set.
Use a bounded measurable representative for the shift on
the exceptional null set. -/
theorem partner_energy_bound (h : Geometry T.ν V.E.m.snd Z weights D α r B)
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (he : 0 < η) (he' : η ≤ 1) (n i : ℕ) (ht : 0 < t) (ht' : t ≤ 1)
    {ξ : Measure (((X × X) × (ℕ → ι)) × (ℕ → ι))} [IsFiniteMeasure ξ]
    {d Θ : ℝ} (hΘ : 0 ≤ Θ) (hn : ξ.map (partnerPoint T) ≤ ENNReal.ofReal Θ • m)
    (hd : 0 ≤ d) (hs : ∀ᵐ z ∂ξ, |V.partnerOffset z| ≤ d) :
    let W := V.entryDifference B v n i η t
    Integrable (V.partnerEnergy W) ξ ∧
      Real.sqrt (∫ z, V.partnerEnergy W z ∂ξ) ≤
        5 * Real.sqrt Θ * (d/t)^η * V.entryWidth m B v n i η := by
  intro W
  let S := {z | |V.partnerOffset z| ≤ d}
  have hS : MeasurableSet S := measurableSet_le
    (continuous_abs.measurable.comp V.measurable_partnerOffset) measurable_const
  have hb := V.measurable_partnerOffset.indicator hS
  have hu (z) : |S.indicator V.partnerOffset z| ≤ d := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact hz
    rw [indicator_of_notMem hz,abs_zero]
    exact hd
  obtain ⟨hi,hw⟩ := V.entry_variable_shift h hv hc ha he he' n i ht ht'
    (measurable_partnerPoint T) hΘ hn hb hd hu
  have hx : (fun z => shiftEnergy (W (partnerPoint T z)) (S.indicator V.partnerOffset z))
      =ᵐ[ξ] V.partnerEnergy W :=
    hs.mono fun z hz => by simp only [indicator_of_mem (show z ∈ S from hz),partnerEnergy]
  rw [integral_congr_ae hx] at hw
  have hh := ((V.entryWidth_bounds (m := m) h hv hc ha he.le he' n i).2 t ⟨ht,ht'⟩).2
  have hp : 0 ≤ V.entryWidth m B v n i η := (Real.sqrt_nonneg _).trans hh
  exact ⟨hi.congr hx,hw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) hp)⟩

/-- Factor dependence.
The square root of the tail factor cancels the growth of
the shift up to the difference of the two exponents. -/
theorem partner_factor {E H : ℝ} (hE : 0 < E) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hs : 0 < σ) (ht : 0 < t) :
    5 * Real.sqrt (H * E^(-2*γ₁)) * ((A*(2*E)*σ^k*t)/t)^η =
      E^(η-γ₁) * (5 * Real.sqrt H * (2*A)^η * (σ^η)^k) := by
  have he : Real.sqrt (E^(-2*γ₁)) = E^(-γ₁) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hE.le]
    congr 1
    ring
  rw [Real.sqrt_mul hH,he,mul_div_cancel_right₀ _ ht.ne',
    show A*(2*E)*σ^k = (2*A)*E*σ^k by ring,
    Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) hE.le,
    pow_rpow_swap hs.le,sub_eq_add_neg,Real.rpow_add hE]
  ring

/-- One band of changes of partner.
The incoming endpoint bound includes the lower cutoff E,
whereas the gauge uses the upper cutoff twice E. -/
theorem partner_band [IsFiniteMeasure q]
    (h : Geometry T.ν V.stableMeasure Z weights D α r G)
    (H : Visits.Family T.F Z T.ν) (ε : Ioc (0 : ℝ) H.δ)
    (hb : b < 1) (hd : 0 ≤ D) (hr : 0 < r) (hρ : 0 ≤ ρ)
    {E : ℝ} (hE : 0 < E) (hl : 0 ≤ L) (hA : 0 ≤ A) (hs : 0 < σ)
    (hq : FullTests q (V.ReachablePair G D b β r (D*ρ*(2*E)) 0))
    (hn : q.map (pairEndpoint true) ≤ ENNReal.ofReal (L * E^(-2*γ₁)) •
      V.weightedBase (fun x => ENNReal.ofReal (H.w ε x)))
    (hv : EntryEstimates T v γ C a) (hc : 0 ≤ C) (ha : 0 < a)
    (he : 0 < η) (he' : η ≤ 1) (n i : ℕ) (ht : 0 < t) (ht' : t ≤ 1)
    {start : ℕ} (hk : start ≤ k)
    (hu : D*((max b 0)^k * (D*ρ*(2*E)) + D*r^(1+2*β)/(1-max b 0)) ≤ A*(2*E)*σ^k*t) :
    let m := V.weightedBase (fun x => ENNReal.ofReal (H.w ε x))
    let W := V.entryDifference (V.symbolicBoxes G) v n i η t
    let hg := V.symbolic_geometry h
    let ξ := (V.pairEvolution hg q start k).compProd (V.pairKernel hg)
    Integrable (V.partnerEnergy W) ξ ∧
      Real.sqrt (∫ z, V.partnerEnergy W z ∂ξ) ≤ E^(η-γ₁) *
        (5 * Real.sqrt (L * Real.exp (H.C*ε.val*((k:ℝ)+1))) * (2*A)^η * (σ^η)^k) *
          V.entryWidth m (V.symbolicBoxes G) v n i η := by
  intro m W hg ξ
  let _ : IsFiniteMeasure m := (V.weightedBase_visit H ⟨ε,rfl⟩).1
  let _ := V.pairEvolution_finite hg q start k
  have hx := V.partnerOffset_ae h hb hd hr (by positivity) (reachable_evolution h hq start k)
  have hy := V.pairEvolution_le hg H ε true hn start (k+1)
  rw [← V.partnerPoint_map hg q hk,Nat.cast_succ,← ENNReal.ofReal_mul (by positivity),
    mul_right_comm L] at hy
  have hw := V.partner_energy_bound (m := m) hg hv hc ha he he' n i ht ht'
    (by positivity) hy (by positivity) (hx.mono fun _ hz => hz.trans hu)
  rw [partner_factor hE (by positivity) hA hs ht] at hw
  exact hw

end
end Flows.Framework.YoungStructure.Realization
