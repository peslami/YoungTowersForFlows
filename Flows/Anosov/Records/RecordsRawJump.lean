module

public import Flows.Anosov.Records.RecordsOrigins

/-! # The jump integral before normalization -/

@[expose] public section
open Real Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records.ArcPartitions
variable {I Q : ArcCell} {l d x : ℝ} {f h : ℕ → ℝ → ℝ} {s : ℕ → ArcCell → ℝ}
    {m n K : ℕ} {Z : Set ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ArcPartitions I f l}

/-- Restoring cell mass.
Undo normalization on a subset of a cell. -/
theorem restore_mass {E G : Set ℝ} {g : ℝ → ℝ} {C w : ℝ} (he : E ⊆ G) (hp : 0 < ν G)
    (hi : IntegrableOn g E ((ν G)⁻¹ • ν.restrict G))
    (hu : (∫ x in E, g x ∂((ν G)⁻¹ • ν.restrict G)) ≤ C*w) :
    IntegrableOn g E ν ∧ (∫ x in E, g x ∂ν) ≤ C*(ν.real G*w) := by
  have ht : ν G ≠ ∞ := measure_ne_top _ _
  have hh : ν.restrict E = ν G • (((ν G)⁻¹ • ν.restrict G).restrict E) := by
    rw [Measure.restrict_smul,Measure.restrict_restrict_of_subset he,smul_smul,
      ENNReal.mul_inv_cancel hp.ne' ht,one_smul]
  unfold IntegrableOn
  rw [hh,integral_smul_measure,smul_eq_mul]
  exact ⟨hi.smul_measure ht,(mul_le_mul_of_nonneg_left hu ENNReal.toReal_nonneg).trans_eq
    (by rw [Measure.real_def]; ring)⟩

/-- Jump integral.
Restore the original measure in the uniform jump estimate. -/
theorem Bounds.raw_jump {L C A c B b : ℝ} (hb : F.Bounds h s Z K L C A c)
    (hl : 0 < L) (hC : 0 < C) (hK : 0 < K) (hB : 0 ≤ B) (hb' : 0 < b)
    (hz : MeasurableSet Z) :
    ∃ κ R : ℝ, 0 < κ ∧ 0 < R ∧ ∀ d > 0, ∀ m Q, F.Admissible h s d Z m Q →
      ∀ ν : Measure ℝ, ∀ [IsFiniteMeasure ν], 0 < ν Q.labels →
      let μ := (ν Q.labels)⁻¹ • ν.restrict Q.labels
      (∀ j : ℕ, μ.real {x | j < delay h F.cell m x} ≤ B * exp (-(b*↑(K*j:ℕ)))) →
        let E := F.earlier h s d Z m Q
        let w := fun x => (d/F.cutScale h s d x)^κ
        IntegrableOn w E ν ∧ (∫ x in E, w x ∂ν) ≤ R * (ν.real Q.labels*(d/s m Q)^κ) := by
  obtain ⟨κ,hk,R,hr⟩ := hb.jump hl hC hK hB hb' hz
  refine ⟨κ,max 1 R,hk,lt_max_of_lt_left zero_lt_one,?_⟩
  intro d hd m Q hq μ _ hp ξ ht E w
  have he : ξ univ = 1 := by
    unfold ξ
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hp.ne' (measure_ne_top _ _)]
  have : IsFiniteMeasure ξ := ⟨he.trans_lt ENNReal.one_lt_top⟩
  have hh := hd.trans hq.above
  obtain ⟨hi,_,hu⟩ := hr d hd m Q hq.1 hh ξ (by simp [Measure.real_def,he]) ht
  have hs : E ⊆ Q.labels := fun _ hx => hx.1.2
  exact restore_mass hs hp hi (hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (div_nonneg hd.le hh.le) _)))

end Flows.Anosov.Records.ArcPartitions
