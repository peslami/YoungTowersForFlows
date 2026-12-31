module

public import Flows.Anosov.Records.RecordsSquare

/-! # Lower bound on a single stopping component -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Records
variable {ν σ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {ι : Type} {I : ArcCell} {J : Set ℝ} {L R c e s : ℝ}
    {τ : ℝ → ℝ → ℝ → ℝ → ℝ}

/-- Circuit evaluation.
Evaluate the temporal displacement at the four labels. -/
def evaluate (τ : ℝ → ℝ → ℝ → ℝ → ℝ) (p : (ℝ × ℝ × ℝ) × ℝ × ℝ) :=
  τ p.1.1 p.1.2.1 p.2.1 p.2.2

/-- Mass of four portions.
Use the two normalized arc factors and two stable factors. -/
theorem Stopping.four (P : Stopping ν ι) (i : ι) (M : ℝ)
    {D E G H : Set ℝ} (hd : MeasurableSet D) (he : MeasurableSet E)
    (hs : D ⊆ P.piece i) (ht : E ⊆ P.piece i) :
    (P.component M σ i).real ((D ×ˢ E ×ˢ univ) ×ˢ G ×ˢ H) =
      ((ν.real D / ν.real (P.piece i)) * (ν.real E / ν.real (P.piece i))) *
        (σ.real G * σ.real H) := by
  let := P.arc_finite i
  have h (S : Set ℝ) (hm : MeasurableSet S) (hu : S ⊆ P.piece i) :
      (P.arc i).real S = ν.real S / ν.real (P.piece i) := by
    rw [arc,measureReal_def,smul_apply,smul_eq_mul,Measure.restrict_apply hm,
      inter_eq_self_of_subset_left hu,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
    rfl
  have hf : Measurable (fun p : ℝ × ℝ => (p.1,p.2,M)) := by fun_prop
  have hp : (fun p : ℝ × ℝ => (p.1,p.2,M)) ⁻¹' (D ×ˢ E ×ˢ univ) = D ×ˢ E := by
    ext p
    simp
  rw [component,measureReal_prod_prod,measureReal_prod_prod G H,
    measureReal_def (μ := Measure.map _ _),
    Measure.map_apply hf (hd.prod (he.prod MeasurableSet.univ)),hp]
  rw [← measureReal_def,measureReal_prod_prod,h _ hd hs,h _ he ht]

/-- Component square.
Restrict the integral to the four portions giving large displacement. -/
theorem CellLower.square (h : CellLower τ J c e s I)
    (P : Stopping ν ι) (i : ι) (hi : P.piece i = I.labels)
    (hL : 0 < L) (hR : 0 < R) (hc : 0 < c) (hs : 0 ≤ s)
    (hw : ∀ D, Portion D I.labels e → L ≤ ν.real D / ν.real I.labels)
    (hv : ∀ G, Portion G J e → R ≤ σ.real G)
    (M : ℝ) (ht : Integrable (fun p => evaluate τ p ^ 2) (P.component M σ i)) :
    (L^2*R^2*c^2)*s^2 ≤ ∫ p, evaluate τ p ^ 2 ∂P.component M σ i := by
  obtain ⟨D,E,G,H,hd,he,hg,hh,g⟩ := h
  let S := (D ×ˢ E ×ˢ (univ : Set ℝ)) ×ˢ G ×ˢ H
  let μ := P.component M σ i
  let := P.arc_finite i
  have hμ : IsFiniteMeasure μ := by unfold μ Stopping.component; infer_instance
  have hm : MeasurableSet S :=
    (hd.measurable.prod (he.measurable.prod MeasurableSet.univ)).prod
      (hg.measurable.prod hh.measurable)
  have hb : L^2*R^2 ≤ μ.real S := by
    unfold μ S
    rw [P.four i M hd.measurable he.measurable (by rw [hi]; exact hd.subset)
      (by rw [hi]; exact he.subset)]
    rw [hi,pow_two,pow_two]
    exact mul_le_mul (mul_le_mul (hw D hd) (hw E he) hL.le
      (div_nonneg measureReal_nonneg measureReal_nonneg))
      (mul_le_mul (hv G hg) (hv H hh) hR.le measureReal_nonneg) (by positivity) (by positivity)
  calc
    _ = (L^2*R^2)*(c*s)^2 := by ring
    _ ≤ μ.real S * (c*s)^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = ∫ _ in S, (c*s)^2 ∂μ := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ p in S, evaluate τ p ^ 2 ∂μ := by
      apply setIntegral_mono_on (integrable_const _) ht.integrableOn hm
      intro p hp
      have h' := g _ hp.1.1 _ hp.1.2.1 _ hp.2.1 _ hp.2.2
      exact (pow_le_pow_left₀ (mul_nonneg hc.le hs) h' 2).trans_eq (sq_abs _)
    _ ≤ ∫ p, evaluate τ p ^ 2 ∂μ := setIntegral_le_integral ht
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)

end Flows.Anosov.Records
