module

public import Flows.Anosov.Visits.VisitsJacobian

/-! # Common powers for both signed weights -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flow Transverse Visits Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {α B δ : ℝ} {V : Volume M} {ι : Type*} {P : ι → Measure M → Prop}

omit [BorelSpace M] in
/-- Finite families.
Take the minimum exponent and rate on a finite collection. -/
theorem finite_decay (s : Finset ι) (F : M → ℝ)
    (h : ∀ i ∈ s, ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ Ioc 0 ε, ∃ D d : ℝ,
      0 < D ∧ 0 < d ∧ Decay A F (P i) ρ D d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ Ioc 0 ε, ∃ D d : ℝ,
      0 < D ∧ 0 < d ∧ Decay A F (fun ξ => ∃ i ∈ s, P i ξ) ρ D d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,one_pos,fun _ _ => ⟨1,1,one_pos,one_pos,fun _ h' => by simp at h'⟩⟩
  | @insert i s _ ih =>
    obtain ⟨ε,hε,hc⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨η,hη,hd⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨min ε η,lt_min hε hη,?_⟩
    intro ρ hr
    obtain ⟨C,c,hC,hc',h₁⟩ := hc ρ ⟨hr.1,hr.2.trans (min_le_left _ _)⟩
    obtain ⟨D,d,hD,hd',h₂⟩ := hd ρ ⟨hr.1,hr.2.trans (min_le_right _ _)⟩
    refine ⟨max C D,min c d,hC.trans_le (le_max_left _ _),lt_min hc' hd',?_⟩
    rintro ξ ⟨j,hj,hj'⟩
    rcases Finset.mem_insert.mp hj with rfl|hs
    · exact h₁.weaken hC (le_max_left _ _) (min_le_left _ _) ξ hj'
    exact h₂.weaken hD (le_max_right _ _) (min_le_right _ _) ξ ⟨j,hs,hj'⟩

/-- Decay on charts.
Require exponential integral estimates for each negative mean observable. -/
def ChartDecay (A : Flow M) (μ : Measure M) (α : ℝ) (P : Measure M → Prop) :=
  ∀ (F : M → ℝ) (B : ℝ), Framework.HolderControl F α B → (∫ x, F x ∂μ) < 0 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ Ioc 0 ε, ∃ D d : ℝ,
      0 < D ∧ 0 < d ∧ Decay A F P ρ D d

/-- Terminal chart.
Apply the chart estimate for each sign. -/
theorem chart_decay {b : Chart M} {z : ℝ × ℝ} {r c C L : ℝ}
    {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ} {H : ℝ × ℝ → ℝ}
    [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hb : ∀ p, Nonempty (ProductChart A μ p))
    (R : Heights A b) (h : InBox μ b m) (hd : Density m ν σ R.I R.J H c C)
    (N : Heights.Neighborhood A b z r) (hl : 0 < L) (ha : 0 < α) :
    ChartDecay A μ α (Visits.Family μ R N ν σ c L) :=
  fun _ _ hF hm => family_decay ht he hμ hb R h hd N ha hF hm hl

/-- Common power.
Combine inverse Jacobian decay and integrability of the terminal power. -/
theorem terminal_bounds (hμ : μ univ = 1) (s : Finset ι)
    (hs : ∀ i ∈ s, ChartDecay A μ α (P i))
    (v : Reference A V) (hv : ∀ x, DifferentiableAt ℝ (fun t => log (v.jac t x)) 0)
    (ha : 0 < α) (hF : Framework.HolderControl (divergence v) α B)
    (hm : (∫ x, divergence v x ∂μ) = 0) (hδ : 0 < δ) :
    ∃ ρ D d E : ℝ, ρ ∈ Ioo (0:ℝ) 1 ∧ 0 < D ∧ 0 < d ∧ 0 < E ∧
      ∀ ξ, (∃ i ∈ s, P i ξ) →
        (∀ t : ℝ, 0 ≤ t →
          (∫⁻ x, ENNReal.ofReal ((exp (-δ*t) * (v.jac t x)⁻¹)^ρ) ∂ξ) ≤
            ENNReal.ofReal (D * exp (-d*t))) ∧
        (∫⁻ x, (improper A (signed (divergence v) δ true) x)^ρ ∂ξ) ≤ ENNReal.ofReal E := by
  have : CompactSpace M := A.compact
  have hf := hF.continuous ha
  have hi : Integrable (divergence v) μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hreg : Regime (∫ x, divergence v x ∂μ) δ := Or.inr ⟨hm,hδ⟩
  obtain ⟨ρ,D,d,hr,hD,hd,hh⟩ := simultaneous (m := ∫ x, divergence v x ∂μ)
    (F := divergence v) (δ := δ) (A := A) (P := fun ξ => ∃ i ∈ s, P i ξ)
    (fun a h₀ => finite_decay s _ fun i hi' =>
      hs i hi' _ _ (signed_holder hF δ a) (signed_negative hμ hi hreg a h₀))
  let E := exp (ρ*(B+|δ|)) * (∑' n : ℕ, D*exp (-d*n))
  refine ⟨ρ,D,d,max 1 E,hr,hD,hd,one_pos.trans_le (le_max_left _ _),?_⟩
  intro ξ hξ
  constructor
  · intro t ht
    refine le_trans ?_ (hh false (Or.inr hm) ξ hξ t ht)
    apply lintegral_mono
    intro x
    dsimp only
    rw [signed_identity A hf (jac_exponential v hv hf t x)]
    exact le_rfl
  have hu := signed_holder hF δ true
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  exact improper_integral A (hu.continuous ha) (fun x => (Real.norm_eq_abs _).symm.trans_le (hu.bound x)) hu.nonneg
    ⟨hr.1,hr.2.le⟩ hd hD.le (fun n => hh true (Or.inl rfl) ξ hξ n (Nat.cast_nonneg _))

end Flows.Anosov.Records
