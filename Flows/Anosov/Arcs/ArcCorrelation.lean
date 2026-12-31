module

public import Flows.Anosov.Arcs.ArcComparison

/-! # Reduction to ambient correlations and choice of height scale -/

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
variable [BorelSpace M] {μ : Measure M}
    {γ α β F G K D t : ℝ} {g : M → ℝ}

omit [MetricSpace M] [BorelSpace M] in
theorem Test.integrable {f : M → ℝ} (hf : Test f) (ν : Measure M) [IsFiniteMeasure ν] :
    Integrable f ν := by
  obtain ⟨hm,K,hK⟩ := hf
  exact (integrable_const K).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using hK x)

omit [MetricSpace M] [BorelSpace M] in
theorem sub_test {f g : M → ℝ} (hf : Test f) (hg : Test g) :
    Test (fun x => f x - g x) := by
  obtain ⟨hm,K,hK⟩ := hf
  obtain ⟨hn,L,hL⟩ := hg
  exact ⟨hm.sub hn,K+L,fun x => (abs_sub _ _).trans (add_le_add (hK x) (hL x))⟩

/-- Reduction to an ambient correlation.
The projected observable is evaluated on the original unstable arc
with the same horizontal label. -/
theorem Cutoffs.correlation (h : Cutoffs b v δ w k C E) (hp : ContinuousOn (place b) (parameters b))
    (hb : ProductFormula b μ) (hμ : μ univ = 1)
    (hv : v ∈ b.J) (hf : HolderControl (fun x : b.I => f x) γ F)
    (hβ : β ∈ Ioc (0 : ℝ) 1) (ht : HolderControl (spread b (weight b v f w k)) β K)
    (hα : α ∈ Ioc (0 : ℝ) 1) (hg : HolderControl g α G)
    (he : ∀ z ∈ parameters b, |shifted b v z| < δ →
      |g (P.act t (place b z)) - g (P.act t (b.arc z.1.1 v))| ≤ D) :
    |(∫ x, f x * g (P.act t (b.arc x v)) ∂b.ν) -
      (∫ x, f x ∂b.ν) * (∫ p, g p ∂μ)| ≤
    |correlation P μ (spread b (weight b v f w k)) g t| + F * D := by
  let _ : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨R,hR,hr⟩ := projection b hp hv
  let W := spread b (weight b v f w k)
  let q := fun p => g (P.act t p)
  have hq : Measurable q := (hg.continuous hα.1).measurable.comp (P.time t)
  have ht' : Test W := ⟨(ht.continuous hβ.1).measurable,K,fun x => by simpa using ht.bound x⟩
  have hU {S : M → M} (hs : Measurable S) : Test (fun p => W p * q (S p)) := by
    refine ⟨ht'.1.mul (hq.comp hs),K*G,?_⟩
    intro p
    rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact mul_le_mul (ht.bound _) (hg.bound _) (norm_nonneg _) ht.nonneg
  have hu : Test (fun p => W p * q p) := hU measurable_id
  have hv' := hU hR
  have hu' : Test (fun p => W p * (q p - q (R p))) := by
    simpa only [mul_sub] using sub_test hu hv'
  have hdiff : |∫ p, W p * (q p - q (R p)) ∂μ| ≤ F * D := by
    apply h.error hb (f := f) (G := fun p => q p - q (R p)) hu'
      (fun x hx => by simpa using hf.bound ⟨x,hx⟩) hf.nonneg
    intro z hz hs
    rw [hr z hz]
    exact he z hz hs
  simp only [mul_sub] at hdiff
  rw [integral_sub (hu.integrable μ) (hv'.integrable μ)] at hdiff
  have heq : (∫ p, W p * q (R p) ∂μ) = ∫ x, f x * q (b.arc x v) ∂b.ν :=
    h.project hb (f := f) (G := fun p => q (R p)) (g := fun x => q (b.arc x v))
      hv' (fun z hz => congrArg q (hr z hz))
  rw [heq,abs_sub_comm] at hdiff
  unfold Flows.Framework.correlation
  rw [h.mass hb ht',add_comm]
  exact (abs_sub_le _ (∫ p, W p * q p ∂μ) _).trans
    (add_le_add hdiff le_rfl)

end Flows.Anosov.Arcs
namespace Flows.Anosov.Arcs
variable {α r a p d L K c F G t : ℝ}

/-- Height radius and common rate.
The initial radius accommodates the margin of the fixed box, including
at elapsed time zero. -/
theorem height_rate (ha : 0 < a) (hp : 0 < p) (hd : 0 < d) (hr : 0 < r)
    (hL : 0 < L) (hK : 0 < K) (hα : α ∈ Ioc (0 : ℝ) 1)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (ht : 0 ≤ t) :
    let δ := r * exp (-(p/3)*t)
    a * exp (-p*t) * (d/δ^2*F) * G + F * (G * ((L*δ)^α + (K*exp (-c*t))^α)) ≤
      (a*d/r^2 + (L*r)^α + K^α) * exp (-min (p/3*α) (c*α)*t) * F * G := by
  intro δ
  let e := min (p/3*α) (c*α)
  have h₁ : e ≤ p/3*α := min_le_left _ _
  have h₂ : e ≤ c*α := min_le_right _ _
  have h₃ : e ≤ p/3 := h₁.trans (mul_le_of_le_one_right (by positivity) hα.2)
  have hm : exp (-p*t) * (d/δ^2) ≤ d/r^2 * exp (-e*t) := by
    calc
      _ = d/r^2 * exp (-(p/3)*t) := by
        unfold δ
        rw [show -p*t = -(p/3)*t + (-(p/3)*t + -(p/3)*t) by ring,Real.exp_add,Real.exp_add]
        field_simp
      _ ≤ _ := by gcongr
  have hy : (L*δ)^α ≤ (L*r)^α * exp (-e*t) := by
    unfold δ
    rw [← mul_assoc,Real.mul_rpow (by positivity) (by positivity),← Real.exp_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right h₁ ht])
  have hz : (K*exp (-c*t))^α ≤ K^α * exp (-e*t) := by
    rw [Real.mul_rpow hK.le (by positivity),← Real.exp_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right h₂ ht])
  calc
    _ = a * (exp (-p*t) * (d/δ^2)) * F * G + F * (G * ((L*δ)^α + (K*exp (-c*t))^α)) := by ring
    _ ≤ a * (d/r^2 * exp (-e*t)) * F * G +
          F * (G * ((L*r)^α * exp (-e*t) + K^α * exp (-e*t))) := by gcongr
    _ = _ := by unfold e; ring

end Flows.Anosov.Arcs
