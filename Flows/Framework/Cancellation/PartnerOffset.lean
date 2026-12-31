module

public import Flows.Framework.Cancellation.DensityCost

/-! # Change of partner along continuing pairs -/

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

/-- Relative shift of the second endpoint.
Use the first translation as the common origin of height. -/
def partnerOffset (z : ((X × X) × (ℕ → ι)) × (ℕ → ι)) :=
  V.returnShift z.1.1.2 z.1.2 z.2 - V.returnShift z.1.1.1 z.1.2 z.2

/-- Measurable relative shift.
Project to each endpoint before taking the difference. -/
theorem measurable_partnerOffset : Measurable V.partnerOffset :=
  (V.measurable_returnShift.comp (((measurable_pairEndpoint true).comp measurable_fst).prodMk
    measurable_snd)).sub (V.measurable_returnShift.comp
      (((measurable_pairEndpoint false).comp measurable_fst).prodMk measurable_snd))

/-- Cancellation of the return time.
The remaining displacement has the sign of the second
translation minus the first. -/
theorem partnerOffset_eq (z : ((X × X) × (ℕ → ι)) × (ℕ → ι)) :
    V.partnerOffset z =
      displacement T.B.shift z.1.1.1 z.1.1.2 (V.π z.1.2) (V.π z.2) := by
  unfold partnerOffset returnShift displacement
  ring

/-- Offset at a reachable pair.
Apply the displacement estimate before projecting away
the new past. -/
theorem partnerOffset_ae [IsFiniteMeasure q]
    (h : Geometry T.ν V.stableMeasure Z weights D α r G)
    (hb : b < 1) (hd : 0 ≤ D) (hr : 0 < r) (hR : 0 ≤ R)
    (hq : FullTests q (V.ReachablePair G D b β r R k)) :
    ∀ᵐ z ∂q.compProd (V.pairKernel (V.symbolic_geometry h)), |V.partnerOffset z| ≤
      D * ((max b 0)^k * R + D*r^(1+2*β)/(1-max b 0)) := by
  let P := fun z => |V.partnerOffset z| ≤
    D * ((max b 0)^k * R + D*r^(1+2*β)/(1-max b 0))
  have ht : FullTests (q.compProd (V.pairKernel (V.symbolic_geometry h))) P := by
    apply hq.compProd
    intro p hp
    refine (V.pairChoice_step h hp.1 hp.ready).mono fun y hy => ?_
    obtain ⟨_,l,l',s,u,hs,h₀,rfl⟩ := hp
    have he := hy.phase.trans (mul_le_mul_right (hs.gauge le_rfl hb hd hr hR h₀) _)
    rw [← ENNReal.ofReal_mul hd] at he
    have ht := sub_pos.mpr (max_lt hb zero_lt_one)
    unfold P
    rw [V.partnerOffset_eq]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
  exact ht {z | P z} (measurableSet_le (continuous_abs.measurable.comp V.measurable_partnerOffset) measurable_const)
    fun _ hx => hx

/-- Decay of the additive error.
The logarithmic horizon converts the spare power of the
scale into geometric decay in the number of returns. -/
theorem partner_power (hr : 0 < r) (hβ : 0 < β) (hk : (k : ℝ) ≤ Real.log (1/r))
    (ht : r^(1+β/2) ≤ t) : r^(1+2*β) ≤ Real.exp (-3*β/2)^k * t := by
  rw [show 1+2*β = 3*β/2 + (1+β/2) by ring,Real.rpow_add hr]
  refine mul_le_mul ?_ ht (by positivity) (by positivity)
  rw [Real.rpow_def_of_pos hr,← Real.exp_nat_mul,Real.exp_le_exp]
  rw [one_div,Real.log_inv] at hk
  nlinarith

/-- Uniform rate on factor bands.
Choose one rate for the multiplicative and additive parts
of the gauge estimate, allowing negative gauge coefficients. -/
theorem partner_scale (hb : b < 1) (hd : 0 ≤ D) (hβ : 0 < β) :
    ∃ A σ : ℝ, 0 ≤ A ∧ 0 < σ ∧ σ < 1 ∧
    ∀ {r ρ L t : ℝ} {k : ℕ}, 0 < r → 0 ≤ ρ → ρ ≤ t → 1 ≤ L →
      (k : ℝ) ≤ Real.log (1/r) → r^(1+β/2) ≤ t →
      D * ((max b 0)^k * (D*ρ*L) + D*r^(1+2*β)/(1-max b 0)) ≤ A*L*σ^k*t := by
  let σ := max (max b 0) (Real.exp (-3*β/2))
  have hs : 0 < σ := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have h₀ := max_lt hb zero_lt_one
  have hp := sub_pos.mpr h₀
  refine ⟨D*(D+D/(1-max b 0)),σ,by positivity,hs,max_lt h₀
    (Real.exp_lt_one_iff.mpr (by linarith)),?_⟩
  intro r ρ L t k hr hρ ht hl hk hu
  have ht' := hρ.trans ht
  have hl' : 0 ≤ L := by linarith
  have hx := pow_le_pow_left₀ (le_max_right b 0) (show max b 0 ≤ σ from le_max_left _ _) k
  have hy := (partner_power hr hβ hk hu).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp (-3*β/2) ≤ σ from le_max_right _ _) k) ht')
  calc
    _ ≤ D * (σ^k * (D*t*L) + D*(σ^k*t*L)/(1-max b 0)) := by
      have he := hy.trans (le_mul_of_one_le_right (by positivity) hl)
      gcongr
    _ = _ := by ring

end
end Flows.Framework.YoungStructure.Realization
