module

public import Flows.Anosov.Arcs.ArcProjection
public import Flows.Anosov.Sections.SectionSpeed

/-! # Comparison on the height support -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
open Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M]
    {P : BorelFlow M}

variable {b : Box P} {v δ C E : ℝ} {f w k : ℝ → ℝ}

/-- Comparison on the height support.
The right side depends on the horizontal factor and the prescribed
error bound. The height factor may have arbitrarily narrow support. -/
theorem Cutoffs.error (h : Cutoffs b v δ w k C E) {μ : Measure M} (hp : ProductFormula b μ) {G : M → ℝ} {F D : ℝ}
    (ht : Test (fun p => spread b (weight b v f w k) p * G p))
    (hf : ∀ x ∈ b.I, |f x| ≤ F) (hF : 0 ≤ F)
    (hG : ∀ z ∈ parameters b, |shifted b v z| < δ → |G (place b z)| ≤ D) :
    |∫ p, spread b (weight b v f w k) p * G p ∂μ| ≤ F * D := by
  let _ : IsFiniteMeasure b.ν := ⟨b.mass.trans_lt ENNReal.one_lt_top⟩
  rw [weighted_integral b hp v f w k G ht,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := F*D) ?_).trans_eq ?_
  · filter_upwards [(marginal_support b).1] with x hx
    refine (norm_integral_le_of_norm_le (h.vertical.integrable.const_mul (F*D)) ?_).trans_eq ?_
    · filter_upwards [(marginal_support b).2] with y hy
      let q := fun s : ℝ => k (shifted b v ((x,y),s))
      have hq : Integrable q volume :=
        (measurePreserving_sub_right volume (b.D (x,y)-b.D (x,v))).integrable_comp_of_integrable
          h.height.integrable
      refine (norm_integral_le_of_norm_le
        (hq.integrableOn.const_mul (F*D*w y)) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        let z := ((x,y),s)
        change ‖f x * w y * k (shifted b v z) * G (place b z)‖ ≤ F*D*w y*k (shifted b v z)
        by_cases hz : k (shifted b v z) = 0
        · simp [hz]
        have hs' := mem_ball.mp (h.support hz)
        rw [Real.dist_eq,sub_zero] at hs'
        have hb := hG z ⟨⟨hx,hy⟩,hs⟩ hs'
        have hw := h.vertical.nonneg y
        have hk := h.height.nonneg (shifted b v z)
        rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg hw,abs_of_nonneg hk,
          show F*D*w y*k (shifted b v z) = F*w y*k (shifted b v z)*D by ring]
        gcongr
        exact hf x hx
      simp only [q,integral_const_mul]
      rw [mul_assoc (F*D),h.section_mass]
    rw [integral_const_mul,h.vertical.mass,mul_one]
  simp [Measure.real,b.mass]

variable [ChartedSpace Space M] {A : Flow M} {α G : ℝ} {g : M → ℝ}

omit [MeasurableSpace M] [ChartedSpace Space M] in
theorem observable_difference (hg : HolderControl g α G) (ha : α ∈ Ioc (0 : ℝ) 1)
    {p q : M} {D : ℝ} (hd : dist p q ≤ D) : |g p - g q| ≤ G * D^α := by
  rw [← Real.norm_eq_abs]
  exact (hg.variation p q).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hd ha.1.le) hg.nonneg)

/-- Height error and stable contraction.
Use the exact height difference to compare stable points. The remaining
time error is bounded by the support radius of the height factor. -/
theorem comparison (b : Box P) (hp : P.act = A.act) :
    ∃ L K c : ℝ, 0 < L ∧ 0 < K ∧ 0 < c ∧
    ∀ v ∈ b.J, ∀ α, α ∈ Ioc (0 : ℝ) 1 → ∀ g G, HolderControl g α G →
    ∀ t : ℝ, 0 ≤ t → ∀ δ, ∀ z ∈ parameters b, |shifted b v z| < δ →
      |g (P.act t (place b z)) - g (P.act t (b.arc z.1.1 v))| ≤
        G * ((L*δ)^α + (K*exp (-c*t))^α) := by
  obtain ⟨L,hL,hl⟩ := A.orbit_speed
  obtain ⟨K,_,c,hK,_,hc,_,hk⟩ := b.shifts
  refine ⟨L,K,c,hL,hK,hc,?_⟩
  intro v hv α ha g G hg t ht δ z hz hs
  let q := P.act (t + b.D z.1 - b.D (z.1.1,v)) (b.arc z.1.1 z.1.2)
  have h₁ : dist (P.act t (place b z)) q ≤ L * δ := by
    unfold q place
    rw [hp,A.add]
    refine (hl _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    rw [show t + z.2 - (t + b.D z.1 - b.D (z.1.1,v)) = shifted b v z by unfold shifted; ring]
    exact hs.le
  have h₂ : dist q (P.act t (b.arc z.1.1 v)) ≤ K * exp (-c*t) :=
    hk _ hz.1.1 _ hz.1.2 v hv t ht
  rw [mul_add]
  exact (abs_sub_le _ (g q) _).trans
    (add_le_add (observable_difference hg ha h₁) (observable_difference hg ha h₂))

end Flows.Anosov.Arcs
