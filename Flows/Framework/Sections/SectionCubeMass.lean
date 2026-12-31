module

public import Flows.Framework.Sections.SectionCube
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # The endpoint measure in an arbitrary-dimensional section cube -/

@[expose] public section
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionCube
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : Set (X × X)}

/-- Restriction to the allowed steps.
At a point of the first projection, normalize the restriction to the
corresponding fiber. The value on a null fiber is the zero measure. -/
def endpoint (μ : Measure X) (R : Set (X × X)) (x : X) :=
  (μ (Prod.mk x ⁻¹' R))⁻¹ • μ.restrict (Prod.mk x ⁻¹' R)

/-- Measurability in the starting coordinate. -/
theorem endpoint_measurable [IsFiniteMeasure μ] (hr : MeasurableSet R) :
    Measurable (endpoint μ R) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he : MeasurableSet (Prod.snd ⁻¹' s ∩ R) := (measurable_snd hs).inter hr
  simp_rw [endpoint, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  exact (measurable_measure_prodMk_left (ν:=μ) hr).inv.mul
    (measurable_measure_prodMk_left (ν:=μ) he)

/-- Mass on a positive fiber. -/
theorem endpoint_mass [IsFiniteMeasure μ] {x : X} (hx : 0 < μ (Prod.mk x ⁻¹' R)) :
    endpoint μ R x univ = 1 := by
  rw [endpoint,smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hx.ne' (measure_ne_top _ _)

/-- Support on the allowed steps. -/
theorem endpoint_mem (hr : MeasurableSet R) (x : X) : ∀ᵐ u ∂endpoint μ R x, (x,u) ∈ R :=
  Measure.ae_smul_measure (ae_restrict_mem (measurable_prodMk_left hr)) _

/-- Upper bound by the reverse fiber mass.
The measure on the first projection need not be normalized. -/
theorem endpoint_bound [IsFiniteMeasure μ] (hr : MeasurableSet R) {a C : ℝ≥0∞}
    (ha : 0 < a) (ha' : a ≠ ∞)
    (hl : ∀ᵐ x ∂μ, a ≤ μ (Prod.mk x ⁻¹' R))
    (hu : ∀ᵐ u ∂μ, μ ((fun x => (x,u)) ⁻¹' R) ≤ C*a)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, ∫⁻ u, g u ∂endpoint μ R x ∂μ ≤ C * ∫⁻ u, g u ∂μ := by
  let f := R.indicator (g ∘ Prod.snd)
  have hf : Measurable f := (hg.comp measurable_snd).indicator hr
  calc
    _ ≤ ∫⁻ x, a⁻¹ * ∫⁻ u, f (x,u) ∂μ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hl] with x hx
      have he : (fun u => f (x,u)) = (Prod.mk x ⁻¹' R).indicator g := by
        ext u
        by_cases h : (x,u) ∈ R <;> simp [f, Set.indicator, Set.mem_preimage, h]
      rw [endpoint,lintegral_smul_measure,he,lintegral_indicator (measurable_prodMk_left hr)]
      exact mul_le_mul_left (ENNReal.inv_le_inv.mpr hx) _
    _ = a⁻¹ * ∫⁻ u, ∫⁻ x, f (x,u) ∂μ ∂μ := by
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr ha.ne')]
      exact congrArg (a⁻¹ * ·) (lintegral_lintegral_swap hf.aemeasurable)
    _ ≤ a⁻¹ * ∫⁻ u, g u * (C*a) ∂μ := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [hu] with u hu'
      have he : (fun x => f (x,u)) =
          ((fun x => (x,u)) ⁻¹' R).indicator (fun _ => g u) := by
        ext x
        by_cases h : (x,u) ∈ R <;> simp [f, Set.indicator, Set.mem_preimage, h]
      rw [he, lintegral_indicator (measurable_prodMk_right hr), setLIntegral_const]
      exact mul_le_mul_right hu' _
    _ = _ := by
      rw [lintegral_mul_const _ hg,show a⁻¹ * ((∫⁻ u, g u ∂μ) * (C*a)) =
        (a⁻¹ * a) * (C * ∫⁻ u, g u ∂μ) by ac_rfl, ENNReal.inv_mul_cancel ha.ne' ha', one_mul]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : ℕ}
    {F : X → EuclideanSpace ℝ (Fin d)} {u : Fin d → ℝ} {b w δ c D : ℝ}

/-- Relative masses of testing cubes.
The factor on each side is the mass before normalization. -/
structure Tests (μ : Measure X) (F : X → EuclideanSpace ℝ (Fin d))
    (u : Fin d → ℝ) (b δ c D : ℝ) : Prop where
  measurable : Measurable F
  positive : 0 < μ univ
  inside : ∀ᵐ x ∂μ, ∀ j, F x j ∈ Ico (u j) (u j+b)
  bounds : ∀ (p : Fin d → ℝ) (s : ℝ), δ/(200*d) ≤ s →
    (∀ j, u j ≤ p j ∧ p j+s ≤ u j+b) →
    μ {x | ∀ j, F x j ∈ Ico (p j) (p j+s)} ∈ Icc
      (ENNReal.ofReal (c*(s/b)^d) * μ univ) (ENNReal.ofReal (D*(s/b)^d) * μ univ)

/-- Allowed steps.
Coordinate i determines the lower bound for the circuit. -/
def steps (F : X → EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (u : Fin d → ℝ) (b w : ℝ) :=
  {p : X × X | ∀ j, if j = i then directed (u j) b w w (F p.1 j) (F p.2 j)
    else directed (u j) b (w/d) 0 (F p.1 j) (F p.2 j)}

/-- Both masses at a common scale.
The reverse mass is bounded by the forward lower bound times
a factor independent of the box side and the increment. -/
theorem Tests.masses (h : Tests μ F u b δ c D) (i : Fin d)
    (hw : 0 < w) (hs : 4*w ≤ b) (hδ : δ ≤ w) (hc : 0 < c) :
    let R := steps F i u b w
    let m := ENNReal.ofReal (c*(w/(100*d)/b)^d) * μ univ
    (∀ᵐ x ∂μ, m ≤ μ (Prod.mk x ⁻¹' R)) ∧
      ∀ t, μ ((fun x => (x,t)) ⁻¹' R) ≤ ENNReal.ofReal ((400*d:ℝ)^d*D/c)*m := by
  intro R m
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by have := i.isLt; omega)
  have hp := zero_lt_one.trans_le hd
  have hb : 0 < b := by linarith only [hw,hs]
  have hl : δ/(200*d) ≤ w/(100*d) := by
    rw [show δ/(200*d) = (δ/2)/(100*d) by ring]
    gcongr
    linarith only [hw,hδ]
  constructor
  · filter_upwards [h.inside] with x hx
    obtain ⟨p,he⟩ := forward_cell i u hw hs hx
    have hm := (h.bounds p _ hl (fun j => ⟨(he j).1,(he j).2.1⟩)).1
    exact hm.trans (measure_mono fun t ht j => (he j).2.2 _ (ht j))
  intro t
  obtain ⟨p,he⟩ := reverse_cell i u (F t) hw hs
  have hl' : δ/(200*d) ≤ 4*w :=
    (hl.trans (div_le_self hw.le (by linarith only [hd]))).trans (by linarith only [hw])
  have hm := (h.bounds p _ hl' (fun j => ⟨(he j).1,(he j).2.1⟩)).2
  have he' : D*(4*w/b)^d = (400*d:ℝ)^d*D/c * (c*(w/(100*d)/b)^d) := by
    rw [show 4*w/b = (400*d:ℝ)*(w/(100*d)/b) by field_simp; ring, mul_pow]
    field_simp
  rw [he', ENNReal.ofReal_mul' (by positivity), mul_assoc] at hm
  refine le_trans (measure_mono_ae ?_) hm
  filter_upwards [h.inside] with x hx
  exact fun ht j => (he j).2.2 _ (hx j) (ht j)

/-- Measurable steps.
The choice of direction uses one coordinate at a time. -/
theorem steps_borel (hf : Measurable F) (i : Fin d) (u : Fin d → ℝ) (b w : ℝ) :
    MeasurableSet (steps F i u b w) := by
  unfold steps
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have hx : Measurable (fun p : X × X => F p.1 j) :=
    (PiLp.continuous_apply 2 _ j).measurable.comp (hf.comp measurable_fst)
  have hy : Measurable (fun p : X × X => F p.2 j) :=
    (PiLp.continuous_apply 2 _ j).measurable.comp (hf.comp measurable_snd)
  by_cases h : j = i
  · simp only [ite_eq_left h]
    exact ((measurableSet_le hx measurable_const).inter ((hy.sub hx) measurableSet_Icc)).union
      ((measurableSet_lt measurable_const hx).inter ((hx.sub hy) measurableSet_Icc))
  simp only [ite_eq_right h]
  exact ((measurableSet_le hx measurable_const).inter ((hy.sub hx) measurableSet_Icc)).union
    ((measurableSet_lt measurable_const hx).inter ((hx.sub hy) measurableSet_Icc))

/-- Second endpoint.
At fixed x normalize the restriction to the allowed steps
from x. Integrate the result against the original measure. -/
theorem Tests.second [IsFiniteMeasure μ] (h : Tests μ F u b δ c D) (i : Fin d)
    (hw : 0 < w) (hs : 4*w ≤ b) (hδ : δ ≤ w) (hc : 0 < c)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, ∫⁻ t, g t ∂endpoint μ (steps F i u b w) x ∂μ) ≤
      ENNReal.ofReal ((400*d:ℝ)^d*D/c) * ∫⁻ t, g t ∂μ := by
  obtain ⟨hl,hu⟩ := h.masses i hw hs hδ hc
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by have := i.isLt; omega)
  have hp := zero_lt_one.trans_le hd
  have hb : 0 < b := by linarith only [hs,hw]
  exact endpoint_bound (steps_borel h.measurable i u b w)
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' h.positive.ne')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hl (ae_of_all μ hu) hg

end Flows.Framework.SectionCube
