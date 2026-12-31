module

public import Flows.Anosov.Arcs.ArcCentered
public import Flows.Anosov.Arcs.ArcIntervalTest

/-! # From weighted estimates to normalized intervals -/

@[expose] public section
open Flows.Framework
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Arcs
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] {P : BorelFlow M}
    {μ : Measure M} {b : Family M}

/-- Uniform weighted estimate. -/
def Weighted (P : BorelFlow M) (μ : Measure M) (b : Family M) : Prop :=
  ∀ γ α, γ ∈ Ioc (0 : ℝ) 1 → α ∈ Ioc (0 : ℝ) 1 →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ v ∈ b.J, ∀ g G, HolderControl g α G →
    ∀ t : ℝ, 0 ≤ t →
    ∀ f : ℝ → ℝ, Function.support f ⊆ b.inner → ∀ F,
      HolderControl (fun x : b.I => f x) γ F →
      |(∫ x, f x * g (P.act t (b.arc x v)) ∂b.ν) -
        (∫ x, f x ∂b.ν) * (∫ x, g x ∂μ)| ≤ C * Real.exp (-c*t) * F * G

/-- Common constants for both arc estimates. -/
def Estimates (P : BorelFlow M) (μ : Measure M) (b : Family M) : Prop :=
  ∀ γ α, γ ∈ Ioc (0 : ℝ) 1 → α ∈ Ioc (0 : ℝ) 1 →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ v ∈ b.J, ∀ g G, HolderControl g α G →
    ∀ t : ℝ, 0 ≤ t →
    (∀ f : ℝ → ℝ, Function.support f ⊆ b.inner → ∀ F,
      HolderControl (fun x : b.I => f x) γ F →
      |(∫ x, f x * g (P.act t (b.arc x v)) ∂b.ν) -
        (∫ x, f x ∂b.ν) * (∫ x, g x ∂μ)| ≤ C * Real.exp (-c*t) * F * G) ∧
    ∀ D, OrdConnected D → D ⊆ b.inner → (interior D).Nonempty →
      |(∫ x in D, g (P.act t (b.arc x v)) ∂b.ν) / b.ν.real D - ∫ x, g x ∂μ| ≤
        C * Real.exp (-c*t) / b.ν.real D * G

/-- Keep the constants of the weighted estimate at the
requested exponent and at exponent one. The latter controls the
endpoint cutoffs independently of the choice of subinterval. -/
theorem full_to_arc (hμ : μ univ = 1) (h : Weighted P μ b) : Estimates P μ b := by
  intro γ α hγ hα
  let : IsFiniteMeasure b.ν := ⟨b.mass.trans_lt (by simp)⟩
  obtain ⟨C,c,hC,hc,hγ'⟩ := h γ α hγ hα
  obtain ⟨A,p,hA,hp,h₁⟩ := h 1 α ⟨zero_lt_one,le_rfl⟩ hα
  obtain ⟨η,B,hη,hB,hsmall⟩ := small_mass b.connected b.full b.bounds
  let K := max C (4*B+2*A)
  let r := min (p/2*η) (p/2)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨K,min c r,hC.trans_le (le_max_left _ _),lt_min hc hr,?_⟩
  intro v hv g G hg t ht
  have hG := hg.nonneg
  constructor
  · intro f hs F hf
    have hF := hf.nonneg
    refine (hγ' v hv g G hg t ht f hs F hf).trans ?_
    have hK : C ≤ K := le_max_left _ _
    have hcr : min c r ≤ c := min_le_left _ _
    gcongr
  intro D ho hD hd
  have hDI : D ⊆ b.I := hD.trans (b.inside.trans interior_subset)
  have hν : 0 < b.ν.real D := by
    obtain ⟨_,_,_,_,_,_,_,_,hb⟩ := b.bounds
    exact (hb D b.I ho b.connected hDI (Subset.refl _) hd).1
  let q := fun x => g (P.act t (b.arc x v))
  let m := ∫ x, g x ∂μ
  have hq : Integrable q b.ν := arc_integrable b hv hα hg t
  have he : |∫ x in D, q x - m ∂b.ν| ≤ (4*B+2*A) * Real.exp (-r*t) * G := by
    refine interval_test b.compact ho hDI hd hp ht hA.le hB hG hsmall
      (hq.sub (integrable_const m)) (fun _ => center_bound μ hμ hα hg _) ?_
    intro w hs F hw
    have hm := (hw.continuous zero_lt_one).aestronglyMeasurable (μ := b.ν)
    have hbound : ∀ᵐ x ∂b.ν, ‖w x‖ ≤ F :=
      ae_of_all _ fun x => hw.bound _
    have hi := (integrable_const (μ := b.ν) F).mono' hm hbound
    have hmul := hq.bdd_mul hm hbound
    simp only [mul_sub,integral_sub hmul (hi.mul_const m),integral_mul_const]
    refine h₁ v hv g G hg t ht w (hs.trans hD) F ?_
    exact ⟨hw.nonneg,fun x => hw.bound x,fun x y => hw.variation x y⟩
  rw [integral_sub hq.integrableOn (integrable_const m),setIntegral_const,smul_eq_mul] at he
  rw [div_sub' hν.ne',abs_div,abs_of_pos hν,div_mul_eq_mul_div]
  have hK : 4*B+2*A ≤ K := le_max_right _ _
  have hcr : min c r ≤ r := min_le_right _ _
  exact div_le_div_of_nonneg_right (he.trans (by gcongr)) hν.le

end Flows.Anosov.Arcs
