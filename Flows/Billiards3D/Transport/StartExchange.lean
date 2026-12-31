import Flows.Billiards3D.Transport.StartFixed

/-! # Exchanges on the compact footprint of the initial variation -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

local notation "J" => (E3 × E3) × ℝ
variable {F : Plane} {a z u : E2} {l s : ℝ} {τ : E2 → ℝ} {g : E2 → E2}
  {H : J → ℝ} {κ : ℝ → ℝ}




local notation "I" => Icc (0:ℝ) 1
variable {D : Set E2} {R : Set ℝ} {m : E2 → ℝ} {f b : E2 → ℝ → ℝ → ℝ}

/-- A continuous integrand on the supported variables. -/
def OnBox (D : Set E2) (R : Set ℝ) (f : E2 → ℝ → ℝ → ℝ) :=
  ContinuousOn (fun x : (E2 × ℝ) × ℝ => f x.1.1 x.1.2 x.2) ((D ×ˢ I) ×ˢ R)

/-- Integrability on the three factors. -/
theorem OnBox.int (hf : OnBox D R f) (hd : IsCompact D) (hr : IsCompact R)
    (hm : Continuous m) :
    Integrable (fun x : (E2 × ℝ) × ℝ => m x.1.1 * f x.1.1 x.1.2 x.2)
      (((volume.restrict D).prod (volume.restrict I)).prod (volume.restrict R)) := by
  rw [Measure.prod_restrict,Measure.prod_restrict,← IntegrableOn]
  exact (((hm.comp (continuous_fst.comp continuous_fst)).continuousOn).mul
    (show ContinuousOn _ _ from hf)).integrableOn_compact ((hd.prod isCompact_Icc).prod hr)

/-- Integral in the plane at fixed tilt and time. -/
theorem OnBox.exchange (hf : OnBox D R f) (hd : IsCompact D) (hr : IsCompact R)
    (hm : Continuous m) :
    (∫ u in D, m u * ∫ l in I, ∫ s in R, f u l s) =
      ∫ l in I, ∫ s in R, ∫ u in D, m u * f u l s := by
  have hi := (hf.int hd hr hm).integral_prod_left
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun u l => ∫ s in R, m u * f u l s) hi]
  refine setIntegral_congr_fun measurableSet_Icc fun l hl => ?_
  have hc : ContinuousOn (fun x : E2 × ℝ => m x.1 * f x.1 l x.2) (D ×ˢ R) := by
    refine (hm.comp continuous_fst).continuousOn.mul ?_
    exact ContinuousOn.comp (show ContinuousOn _ _ from hf)
      (show Continuous (fun x : E2 × ℝ => ((x.1,l),x.2)) by fun_prop).continuousOn
      (fun _ h => ⟨⟨h.1,hl⟩,h.2⟩)
  exact integral_integral_swap (f := fun u s => m u * f u l s) (by
    rw [Measure.prod_restrict,← IntegrableOn]
    exact hc.integrableOn_compact (hd.prod hr))

/-- Split the integrated corrections. -/
theorem OnBox.split (hf : OnBox D R f) (hb : OnBox D R b)
    (hd : IsCompact D) (hr : IsCompact R) (hm : Continuous m) :
    (∫ u in D, m u * ∫ l in I, ((∫ s in R, f u l s)+(∫ s in R, b u l s))) =
      (∫ l in I, ∫ s in R, ∫ u in D, m u * f u l s) +
      (∫ l in I, ∫ s in R, ∫ u in D, m u * b u l s) := by
  rw [← hf.exchange hd hr hm,← hb.exchange hd hr hm]
  simp_rw [← integral_const_mul,mul_add]
  have h₁ := (hf.int hd hr hm).integral_prod_left
  have h₂ := (hb.int hd hr hm).integral_prod_left
  rw [← integral_add h₁.integral_prod_left h₂.integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [h₁.prod_right_ae,h₂.prod_right_ae] with u h h'
  simp_rw [← integral_const_mul]
  exact integral_add h h'

end Flows.Billiards3D.Front.Rotation
