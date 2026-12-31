import Flows.Billiards3D.Collision.Collision

/-! # CollisionMixture -/

open Billiard3D MeasureTheory Set
open scoped ENNReal

namespace Flows.Billiards3D.Collision

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}

/-- A representation by normalized section measures in class zero.
The coefficients integrate to one. Periodic Borel tests descend to the section. -/
def Mixture (T : Table) (P : Params) (w : WParams) (B : ℝ) (Nc : ℕ) : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (lam : Measure Z) (m : Z → ℝ)
      (α : Z → Measure (E3 × E3)),
    IsFiniteMeasure lam ∧ Measurable m ∧ (∀ z, 0 < m z) ∧ Integrable m lam ∧
    (∫ z, m z ∂lam) = 1 ∧ (∀ z, α z ∈ T.cls P w B Nc 0) ∧
    (∀ E, MeasurableSet E → Measurable fun z => α z E) ∧
    ∀ (f : E3 × E3 → ℝ) (L : ℝ), Measurable f → (∀ v x, f (tshift v x) = f x) →
      (∀ x, |f x| ≤ L) →
        Integrable (fun z => m z * ∫ x, f x ∂(α z)) lam ∧
        ∫ x, f x ∂(T.muFlat P.sf) = ∫ z, m z * ∫ x, f x ∂(α z) ∂lam

/-- The measurable representative of the iterate gives the same image. -/
theorem image_cls (h : T.Adm P) {r : ℕ} {ν : Measure (E3 × E3)}
    (hν : ν ∈ T.cls P w B Nc r) :
    Measure.map (T.Fbs P.sf)^[r * Nc] ν ∈ T.cls P w B Nc 0 := by
  obtain ⟨G, hg, hp, e⟩ := hν.2.2
  have eq : (T.Fbs P.sf)^[r * Nc] =ᵐ[ν] (T.Fb P.sf)^[r * Nc] :=
    hν.2.1.mono fun _ hx =>
      Table.iterate_Fbs_eq h.const.finiteHorizon h.const.sep P.sf_pos P.sf_lt_τmin hx _
  rw [Measure.map_congr eq, e]
  exact family_mem_zero h G hg hp Nc

/-- The disintegration in Lemma 20.5, from the CCL source families.
The constant test determines the total coefficient before any change of time. -/
theorem mixture (h : T.Setup P w k₀ C₀ B Nc) : Mixture T P w B Nc := by
  obtain ⟨r, hs⟩ := h.sources 1 le_rfl
  obtain ⟨Z, _, lam, m, ν, hm, hν, ⟨hfin, hme, hker⟩, hd⟩ :=
    hs (fun _ => 1) (fun _ _ => rfl) (fun _ _ => by norm_num)
      fun x _ y _ => by rw [sub_self, abs_zero]; positivity
  have := Table.isProbabilityMeasure_muFlat (T := T) h.adm.const.sep P.sf_lt_τmin h.hor
  have norm : ∀ z, ∫ _, (1 : ℝ) ∂(ν z) = 1 := fun z => by
    have := (hν z).1
    simp
  obtain ⟨hi, he⟩ := hd (fun _ => 1) 1 measurable_const (fun _ _ => rfl) fun _ => by simp
  simp only [norm, mul_one, integral_const, probReal_univ, smul_eq_mul] at hi he
  let F := (T.Fbs P.sf)^[r * Nc]
  have hF : Measurable F := Table.measurable_Fbs.iterate _
  refine ⟨Z, _, lam, m, fun z => Measure.map F (ν z), hfin, hme, hm, hi, he.symm,
    fun z => image_cls h.adm (hν z), ?_, ?_⟩
  · intro E hE
    simp_rw [Measure.map_apply hF hE]
    exact hker _ (hF hE)
  intro f L hf hper hb
  have hk : ∀ v x, f (F (tshift v x)) = f (F x) := by
    intro v x
    unfold F
    rw [Table.iterate_Fbs_tshift, hper]
  obtain ⟨hint, eq⟩ := hd (fun x => f (F x)) L (hf.comp hF) hk (fun _ => hb _)
  have hsupp := Table.ae_muFlat_sigma (T := T) h.adm.const.sep P.sf_lt_τmin
  have inv : ∫ x, f (F x) ∂(T.muFlat P.sf) = ∫ x, f x ∂(T.muFlat P.sf) := by
    refine Eq.trans (integral_congr_ae ?_) (Table.integral_iterate_Fb h.adm hf hper (r * Nc))
    exact hsupp.mono fun _ hx => congrArg f
      (Table.iterate_Fbs_eq h.hor h.adm.const.sep P.sf_pos P.sf_lt_τmin hx _)
  simp only [mul_one, inv] at eq
  simp_rw [integral_map hF.aemeasurable hf.aestronglyMeasurable]
  exact ⟨hint, eq⟩

/-- A common upper bound passes to the invariant section measure. -/
theorem Mixture.bound (h : Mixture T P w B Nc) {f : E3 × E3 → ℝ} {L A : ℝ}
    (hf : Measurable f) (hp : ∀ v x, f (tshift v x) = f x) (hb : ∀ x, |f x| ≤ L)
    (ha : ∀ ν ∈ T.cls P w B Nc 0, ∫ x, f x ∂ν ≤ A) :
    ∫ x, f x ∂(T.muFlat P.sf) ≤ A := by
  obtain ⟨Z, _, lam, m, α, _, _, hm, hi, he, hα, _, hd⟩ := h
  obtain ⟨hi', he'⟩ := hd f L hf hp hb
  rw [he']
  refine (integral_mono hi' (hi.mul_const A) fun z =>
    mul_le_mul_of_nonneg_left (ha _ (hα z)) (hm z).le).trans ?_
  rw [integral_mul_const, he, one_mul]

end Flows.Billiards3D.Collision
