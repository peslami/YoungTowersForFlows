import Flows.Billiards3D.Flow.VolumeSigned
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # VolumeFlux -/

open Set MeasureTheory Billiard3D Billiard3D.Table
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace Flows.Billiards3D.Volume

local notation "Ω" => E3 × E3
variable {T : Table} {i : Fin T.k} {f : Ω → ℝ}

/-- At a fixed obstacle the outer variable is its unit
normal and the inner variable is the outgoing velocity. Both use
unnormalized sphere area. -/
def entry (T : Table) (i : Fin T.k) (y : Ω) := (T.ctr i 0 + T.radius i • y.1,y.2)

/-- Cosine. -/
def cosine (y : Ω) := ENNReal.ofReal ⟪y.2,y.1⟫

/-- Flux. -/
def flux : Measure Ω := (area.prod area).withDensity cosine

/-- Entry measurable. -/
theorem entry_measurable (T : Table) (i : Fin T.k) : Measurable (entry T i) := by
  unfold entry
  fun_prop

/-- Cosine measurable. -/
theorem cosine_measurable : Measurable cosine := by
  unfold cosine
  fun_prop

/-- The square of the radius is the sole area factor outside
the integral in the two unit vectors. -/
theorem outgoing (T : Table) (i : Fin T.k) :
    T.outO (i,0) = ENNReal.ofReal (T.radius i ^ 2) • flux.map (entry T i) := by
  ext A hA
  let k := A.indicator (fun _ => (1:ℝ≥0∞))
  have hk : Measurable k := measurable_const.indicator hA
  have hInd (ν : Measure Ω) : (∫⁻ x, k x ∂ν) = ν A := by
    unfold k
    rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply_univ,one_mul]
  have hm := hk.comp (entry_measurable T i)
  rw [smul_apply,smul_eq_mul,← hInd (T.outO _),← hInd (flux.map _),
    outO,lintegral_outMeasure' (T.radius_pos i) hk,lintegral_map hk (entry_measurable T i)]
  change _ = _ * ∫⁻ y, (k ∘ entry T i) y ∂(area.prod area).withDensity cosine
  rw [lintegral_withDensity_eq_lintegral_mul _ cosine_measurable hm,
    lintegral_prod _ (cosine_measurable.mul hm).aemeasurable]
  congr 1
  exact lintegral_congr fun n => lintegral_congr fun p => mul_comm _ _

/-- Apply the weighted map identity before using Fubini. -/
theorem integral_outgoing (hf : Integrable f (T.outO (i,0))) :
    (∫ x, f x ∂T.outO (i,0)) = T.radius i ^ 2 *
      ∫ n, ∫ p, (cosine (n,p)).toReal * f (entry T i (n,p)) ∂area ∂area := by
  have hr := sq_pos_of_pos (T.radius_pos i)
  rw [outgoing] at hf ⊢
  have hs := (integrable_smul_measure (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top).mp hf
  have hi := (integrable_map_measure hs.aestronglyMeasurable
    (entry_measurable T i).aemeasurable).mp hs
  have hc : ∀ᵐ y ∂area.prod area, cosine y < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have ht := (integrable_withDensity_iff_integrable_smul' cosine_measurable hc).mp hi
  erw [integral_smul_measure,ENNReal.toReal_ofReal hr.le,smul_eq_mul,
    integral_map (entry_measurable T i).aemeasurable hs.aestronglyMeasurable,
    flux,integral_withDensity_eq_integral_toReal_smul cosine_measurable hc,
    integral_prod _ ht]
  rfl

end Flows.Billiards3D.Volume
