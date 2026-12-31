module

public import Flows.Anosov.Passages.TransverseMarginals

/-! # Positive Hölder weights -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Transverse

/-- Weight on a set.
Require uniform positive lower and upper bounds and a Hölder estimate on pairs of points. -/
def Weight {X : Type} [MetricSpace X] (D : Set X) (β : ℝ) (f : X → ℝ) : Prop :=
  ∃ c C K : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ K ∧ (∀ x ∈ D, c ≤ f x ∧ f x ≤ C) ∧
    ∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ K * dist x y ^ β

section
variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {D : Set X} {β : ℝ} {f g : X → ℝ}

/-- Pullback of a weight.
Use a nonexpanding map taking the given set into the weight domain. -/
theorem Weight.pull (h : Weight D β f) (hβ : 0 < β)
    {S : Set Y} {p : Y → X} (hp : MapsTo p S D)
    (hd : ∀ x y, dist (p x) (p y) ≤ dist x y) : Weight S β (f ∘ p) := by
  obtain ⟨a,b,k,ha,hb,hk,hf,hu⟩ := h
  refine ⟨a,b,k,ha,hb,hk,fun _ hx => hf _ (hp hx),fun x hx y hy => ?_⟩
  exact (hu _ (hp hx) _ (hp hy)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hd x y) hβ.le) hk)

/-- Hölder control on the subtype.
Take the larger of the size and variation bounds. -/
theorem Weight.restricted (h : Weight D β f) : ∃ K, Flows.Framework.HolderControl (D.domRestrict f) β K := by
  obtain ⟨a,b,k,ha,hb,hk,hf,hu⟩ := h
  refine ⟨max b k,hb.le.trans (le_max_left _ _),?_,?_⟩
  · intro x
    exact ((abs_of_pos (ha.trans_le (hf _ x.2).1)).trans_le (hf _ x.2).2).trans (le_max_left _ _)
  intro x y
  exact (hu _ x.2 _ y.2).trans (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))

/-- Continuity on the given set.
Use positivity of the exponent and subtype continuity. -/
theorem Weight.continuousOn (h : Weight D β f) (hβ : 0 < β) : ContinuousOn f D := by
  obtain ⟨_,hh⟩ := h.restricted
  exact continuousOn_iff_continuous_domRestrict.mpr (hh.continuous hβ)

/-- Integrability on measurable sets.
Use continuity on the set and the finite upper bound. -/
theorem Weight.integrable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (h : Weight D β f) (hβ : 0 < β) (hd : MeasurableSet D) : IntegrableOn f D μ := by
  have hm := (h.continuousOn hβ).aestronglyMeasurable (μ := μ) hd
  obtain ⟨a,b,_,ha,_,_,hf,_⟩ := h
  apply (integrable_const b).mono' hm
  filter_upwards [ae_restrict_mem hd] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (ha.trans_le (hf x hx).1)]
  exact (hf x hx).2

/-- Positivity at each point.
Use the strictly positive lower bound. -/
theorem Weight.pos (h : Weight D β f) {x : X} (hx : x ∈ D) : 0 < f x := by
  obtain ⟨_,_,_,ha,_,_,hf,_⟩ := h
  exact ha.trans_le (hf x hx).1

/-- Reciprocal of a weight.
Control differences by the square of the reciprocal lower bound. -/
theorem Weight.inv (h : Weight D β f) : Weight D β (fun x => (f x)⁻¹) := by
  obtain ⟨a,b,k,ha,hb,hk,hf,hu⟩ := h
  refine ⟨b⁻¹,a⁻¹,k/(a*a),by positivity,by positivity,by positivity,?_,?_⟩
  · intro x hx
    have hp := ha.trans_le (hf x hx).1
    exact ⟨by simpa using one_div_le_one_div_of_le hp (hf x hx).2,by simpa using one_div_le_one_div_of_le ha (hf x hx).1⟩
  intro x hx y hy
  have hp := ha.trans_le (hf x hx).1
  have hq := ha.trans_le (hf y hy).1
  dsimp only
  rw [← one_div,← one_div,div_sub_div _ _ hp.ne' hq.ne',one_mul,mul_one,
    abs_div,abs_of_pos (mul_pos hp hq),abs_sub_comm,div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (hu x hx y hy) (mul_pos ha ha)
    (mul_le_mul (hf x hx).1 (hf y hy).1 ha.le hp.le)

/-- Product of two weights.
Use the upper bound of each factor in the variation estimate. -/
theorem Weight.mul (h : Weight D β f) (h' : Weight D β g) :
    Weight D β (fun x => f x * g x) := by
  obtain ⟨a,b,k,ha,hb,hk,hf,hu⟩ := h
  obtain ⟨c,d,l,hc,hd,hl,hg,hv⟩ := h'
  refine ⟨a*c,b*d,k*d+b*l,by positivity,by positivity,by positivity,?_,?_⟩
  · intro x hx
    exact ⟨mul_le_mul (hf x hx).1 (hg x hx).1 hc.le (ha.le.trans (hf x hx).1),
      mul_le_mul (hf x hx).2 (hg x hx).2 (hc.le.trans (hg x hx).1) hb.le⟩
  intro x hx y hy
  dsimp only
  rw [show f x*g x-f y*g y = (f x-f y)*g x + f y*(g x-g y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (hc.trans_le (hg x hx).1),abs_of_pos (ha.trans_le (hf y hy).1)]
  exact (add_le_add
    (mul_le_mul (hu x hx y hy) (hg x hx).2 (hc.le.trans (hg x hx).1) (by positivity))
    (mul_le_mul (hf y hy).2 (hv x hx y hy) (abs_nonneg _) hb.le)).trans_eq (by ring)

/-- Constant weight.
Use the constant as both bounds and zero variation. -/
theorem Weight.const {c : ℝ} (hc : 0 < c) : Weight D β (fun _ => c) := by
  exact ⟨c,c,0,hc,hc,le_rfl,fun _ _ => ⟨le_rfl,le_rfl⟩,fun _ _ _ _ => by simp⟩

end
end Flows.Anosov.Transverse
