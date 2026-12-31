module

public import Flows.Anosov.Visits.VisitsGlobalTail

/-! # Bounds on fixed families of arcs -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F χ : M → ℝ} {K : ℝ≥0} {φ : ℝ → ℝ} {B H η a τ C : ℝ}
open Flow Transverse Metric
variable {b : Chart M} {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ} {G : ℝ × ℝ → ℝ}
    {c L : ℝ} {z : ℝ × ℝ} {r : ℝ}
    [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ]

/-- Weight bound.
Specify one exponent and bound for all measures in the family. -/
def WeightBound (A : Flow M) (χ : M → ℝ) (a : ℝ) (P : Measure M → Prop) :=
  ∃ ρ D : ℝ, 0 < ρ ∧ 0 < D ∧ ∀ ξ, P ξ →
    (∫⁻ p, weight A χ a ρ p ∂ξ) ≤ ENNReal.ofReal D

/-- Fractional power bound.
Control the improper integral at every sufficiently small power. -/
def PowerBound (A : Flow M) (F : M → ℝ) (P : Measure M → Prop) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ τ ∈ Ioc (0:ℝ) ε, ∃ C : ℝ, 0 < C ∧ ∀ ξ, P ξ →
    (∫⁻ p, (improper A F p)^τ ∂ξ) ≤ ENNReal.ofReal C

omit [BorelSpace M] in
/-- Smaller weight exponents.
Keep the same upper bound. -/
theorem WeightBound.smaller {P : Measure M → Prop} (h : WeightBound A χ a P) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ ρ ∈ Ioc (0:ℝ) ε, ∀ ξ, P ξ →
      (∫⁻ p, weight A χ a ρ p ∂ξ) ≤ ENNReal.ofReal D := by
  obtain ⟨ε,D,hε,hD,hw⟩ := h
  refine ⟨ε,D,hε,hD,fun ρ hr ξ hξ => le_trans (lintegral_mono ?_) (hw ξ hξ)⟩
  intro p
  simpa only [pow_one] using weight_power A χ a (n := 1) (ε := ρ) (ρ := ε)
    (by simpa only [Nat.cast_one,one_mul] using hr.2) p

/-- Fractional powers on short arcs.
Use a common positive lower bound on the thickening masses. -/
theorem family_power (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hw : ∀ p, Nonempty (ProductChart A μ p))
    (R : Heights A b) (hi : InBox μ b m) (hd : Density m ν σ R.I R.J G c C)
    (N : Heights.Neighborhood A b z r) (hη : 0 < η) (hF : Framework.HolderControl F η B)
    (hn : (∫ x, F x ∂μ) < 0) (hl : 0 < L) :
    PowerBound A F (Family μ R N ν σ c L) := by
  obtain ⟨ε,hε,h⟩ := family_decay ht he hμ hw R hi hd N hη hF hn hl
  refine ⟨min ε 1,lt_min hε zero_lt_one,?_⟩
  intro τ hτ
  obtain ⟨D,d,hD,hc,h'⟩ := h τ ⟨hτ.1,hτ.2.trans (min_le_left _ _)⟩
  let E := exp (τ*B) * (∑' n : ℕ, D*exp (-d*n))
  refine ⟨max 1 E,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro ξ hξ
  exact (improper_integral A (hF.continuous hη) (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) hF.nonneg
    ⟨hτ.1,hτ.2.trans (min_le_right _ _)⟩ hc hD.le
    (fun n => h' ξ hξ n (Nat.cast_nonneg _))).trans (ENNReal.ofReal_le_ofReal (le_max_right 1 E))

omit [IsFiniteMeasure μ] in
/-- Weight on short arcs.
Transfer the ambient weight integral to each normalized arc. -/
theorem Cutoff.family_weight (h : Cutoff K φ) (hχ : Visit χ)
    (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B) (hη : 0 < η)
    (R : Heights A b) (hi : InBox μ b m) (hd : Density m ν σ R.I R.J G c C)
    (N : Heights.Neighborhood A b z r) (hl : 0 < L)
    (hg : GlobalTail A μ (visits A F χ φ) a) :
    WeightBound A (visits A F χ φ) a (Family μ R N ν σ c L) := by
  obtain ⟨D,_,hD⟩ := h.arc hχ hh hF hη R hi hd N
  obtain ⟨ρ,E,hρ,hE,he,_⟩ := hg
  refine ⟨ρ,max E (L⁻¹ * (exp (D*ρ) * E)),hρ,hE.trans_le (le_max_left _ _),?_⟩
  intro ξ hξ
  rcases hξ with rfl|⟨Q,hQ,V,hV,T,hq,hv,hT,hw,hs,hz,y,hy,s,hs',rfl⟩
  · exact he.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hp : ν Q ≠ 0 := by
    intro h₀
    have hn := (ENNReal.ofReal_pos.mpr hl).trans_le hw
    simp [h₀] at hn
  have hu := hD a ρ hρ.le Q hQ V hV T hq hv hT hp hs hz y hy s hs'
  have h' := hu.trans (mul_le_mul_right he _)
  exact (remove_mass hl (exp_pos _) hw h' le_rfl).trans
    (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end Flows.Anosov.Visits
