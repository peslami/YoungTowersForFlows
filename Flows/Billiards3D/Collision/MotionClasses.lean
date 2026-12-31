import Flows.Billiards3D.Collision.MotionSection
import Flows.Billiards3D.Collision.CollisionEstimates

/-! # MotionClasses -/

open Billiard3D Billiard3D.Table MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Motion
open Collision
local notation "X" => E3 × E3

variable {T : Table} {P : Params} {w : WParams} {k N : ℕ} {D B C θ a : ℝ}

/-- The image of class zero and the normalized density on it. -/
def sectionClass (hT : T.FiniteHorizon) (P : Params) (w : WParams) (B : ℝ) (N : ℕ) :=
  (fun ν : Measure X => ν.map (project hT)) '' T.cls P w B N 0

/-- Section weight. -/
def sectionWeight (μ : Measure (Phase T)) (g : Phase T → ℝ) :=
  ENNReal.ofReal (∫ p, g p ∂μ)⁻¹ • μ.withDensity (fun p => ENNReal.ofReal (g p))

/-- Weight ae. -/
theorem weight_ae {μ : Measure (Phase T)} {g f : Phase T → ℝ} (h : g =ᵐ[μ] f) :
    sectionWeight μ g = sectionWeight μ f := by
  unfold sectionWeight
  rw [integral_congr_ae h,withDensity_congr_ae
    (show (fun p => ENNReal.ofReal (g p)) =ᵐ[μ] fun p => ENNReal.ofReal (f p) from
      h.mono fun _ he => congrArg _ he)]

/-- Project density. -/
theorem project_density (hT : T.FiniteHorizon) (ν : Measure X) {g : Phase T → ℝ}
    (hg : Measurable g) :
    (weighted ν (g ∘ project hT)).map (project hT) =
      sectionWeight (ν.map (project hT)) g := by
  unfold sectionWeight weighted
  rw [integral_map (project_meas hT).aemeasurable hg.aestronglyMeasurable,
    Measure.map_smul _ (project_meas hT).aemeasurable]
  congr 1
  ext E he
  rw [Measure.map_apply (project_meas hT) he,withDensity_apply _ he,
    withDensity_apply _ ((project_meas hT) he),setLIntegral_map he hg.ennreal_ofReal (project_meas hT)]
  rfl

/-- Image iterate. -/
theorem image_iterate (hT : T.FiniteHorizon) (ha : T.Adm P) {ν : Measure X}
    (hν : ∀ᵐ x ∂ν, x ∈ T.Sigma P.sf) (n : ℕ) :
    (ν.map (project hT)).map (sectionMap hT P)^[n] =
      (ν.map (T.Fb P.sf)^[n]).map (project hT) := by
  have hm : Measurable (T.Fb P.sf) :=
    ((flow_meas T).comp (measurable_const.prodMk measurable_id)).comp measurable_F
  rw [Measure.map_map ((sectionMap_meas hT P).iterate n) (project_meas hT),
    Measure.map_map (project_meas hT) (hm.iterate n)]
  exact Measure.map_congr (hν.mono fun _ hx => iterate_project hT ha hx n)

/-- Recovery on the quotient for a density prescribed only
on the section. The scale of the logarithmic threshold is unchanged. -/
theorem section_recover (hT : T.FiniteHorizon) (ha : T.Adm P)
    (e : Estimates T P w B N a C θ) {μ : Measure (Phase T)}
    (hμ : μ ∈ sectionClass hT P w B N) {g : Phase T → ℝ} {H ε : ℝ}
    (hH : 1 ≤ H) (hε : 0 < ε) (hb : ∀ p ∈ sectionSet hT P, ε ≤ g p ∧ g p ≤ 1)
    (hl : ∀ p ∈ sectionSet hT P, ∀ q ∈ sectionSet hT P, |g p - g q| ≤ H * dist p q)
    (n : ℕ) (hn : C * (1 + Real.log H + Real.log ε⁻¹) ≤ n) :
    (sectionWeight μ g).map (sectionMap hT P)^[n] ∈ sectionClass hT P w B N := by
  obtain ⟨ν,hν,rfl⟩ := hμ
  have ht : Test hT P g H := by
    refine ⟨by linarith,?_,hl⟩
    intro p hp
    obtain ⟨h₁,h₂⟩ := hb p hp
    rw [abs_of_pos (hε.trans_le h₁)]
    exact h₂.trans hH
  let f := (sectionSet hT P).indicator g
  have hm : Measurable f := ht.extend ha
  have he : g =ᵐ[ν.map (project hT)] f := by
    have hs : ∀ᵐ p ∂ν.map (project hT), p ∈ sectionSet hT P :=
      (ae_map_iff (project_meas hT).aemeasurable (sectionSet_meas hT ha)).mpr
        (hν.2.1.mono fun x hx => ⟨x,hx,rfl⟩)
    exact hs.mono fun _ hx => (indicator_of_mem hx g).symm
  have eq (x : X) (hx : x ∈ T.Sigma P.sf) : (f ∘ project hT) x = g (project hT x) :=
    indicator_of_mem (show project hT x ∈ sectionSet hT P from ⟨x,hx,rfl⟩) g
  have hν' : ∀ᵐ x ∂weighted ν (f ∘ project hT), x ∈ T.Sigma P.sf :=
    (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous ν _)).ae_le hν.2.1
  rw [weight_ae he,← project_density hT ν hm,image_iterate hT ha hν' n]
  refine ⟨_,e.recover ν hν _ H ε (hm.comp (project_meas hT)) hH hε ?_ ?_ n hn,rfl⟩
  · intro x hx
    rw [eq x hx]
    exact hb _ ⟨x,hx,rfl⟩
  · intro x hx y hy
    rw [eq x hx,eq y hy]
    exact ht.pull.lip x hx y hy

/-- Each projected class member has unit mass and lives on
the displaced section. -/
theorem section_unit {hT : T.FiniteHorizon} (ha : T.Adm P) {μ : Measure (Phase T)}
    (h : μ ∈ sectionClass hT P w B N) :
    μ univ = 1 ∧ ∀ᵐ p ∂μ, p ∈ sectionSet hT P := by
  obtain ⟨ν,hν,rfl⟩ := h
  refine ⟨?_,(ae_map_iff (project_meas hT).aemeasurable (sectionSet_meas hT ha)).mpr
    (hν.2.1.mono fun x hx => ⟨x,hx,rfl⟩)⟩
  rw [Measure.map_apply (project_meas hT) MeasurableSet.univ,preimage_univ]
  exact hν.1.measure_univ

/-- A measure of total mass one on the family of
section measures. The density is integrated against the index measure. -/
def Representation (μ : Measure (Phase T)) (U : Set (Measure (Phase T))) : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (lam : Measure Z) (m : Z → ℝ)
      (α : Z → Measure (Phase T)),
    IsFiniteMeasure lam ∧ Measurable m ∧ (∀ z, 0 < m z) ∧ Integrable m lam ∧
    (∫ z, m z ∂lam) = 1 ∧ (∀ z, α z ∈ U) ∧
    (∀ E, MeasurableSet E → Measurable fun z => α z E) ∧
    ∀ (f : Phase T → ℝ) (L : ℝ), Measurable f → (∀ x, |f x| ≤ L) →
      Integrable (fun z => m z * ∫ x, f x ∂(α z)) lam ∧
      ∫ x, f x ∂μ = ∫ z, m z * ∫ x, f x ∂(α z) ∂lam

/-- Section representation. -/
theorem section_representation (hT : T.FiniteHorizon) (h : Mixture T P w B N) :
    Representation (sectionMeasure hT P) (sectionClass hT P w B N) := by
  obtain ⟨Z,mZ,lam,m,α,hf,hm,hp,hi,hu,ha,hb,ht⟩ := h
  refine ⟨Z,mZ,lam,m,fun z => (α z).map (project hT),hf,hm,hp,hi,hu,
    fun z => ⟨_,ha z,rfl⟩,?_,?_⟩
  · intro E he
    simp only [Measure.map_apply (project_meas hT) he]
    exact hb _ ((project_meas hT) he)
  intro f L hfm hfl
  have he (ν : Measure X) : (∫ p, f p ∂ν.map (project hT)) = ∫ x, (f ∘ project hT) x ∂ν :=
    integral_map (project_meas hT).aemeasurable hfm.aestronglyMeasurable
  unfold sectionMeasure
  simp only [he]
  exact ht _ L (hfm.comp (project_meas hT)) (fun v x => congrArg f (project_shift hT v x))
    (fun _ => hfl _)

/-- Decay uses exactly the prefactor and rate of the lifted estimates. -/
theorem section_decay (hT : T.FiniteHorizon) (ha : T.Adm P)
    (e : Estimates T P w B N a C θ) {μ : Measure (Phase T)}
    (hμ : μ ∈ sectionClass hT P w B N) {f : Phase T → ℝ} {L : ℝ}
    (hf : Test hT P f L) (n : ℕ) :
    |∫ p, f ((sectionMap hT P)^[n] p) ∂μ - ∫ p, f p ∂sectionMeasure hT P| ≤ C * θ ^ n * L := by
  obtain ⟨ν,hν,rfl⟩ := hμ
  have hσ := ae_muFlat_sigma (T := T) ha.const.sep P.sf_lt_τmin
  have he : (∫ p, f p ∂sectionMeasure hT P) =
      ∫ x, (f ∘ project hT) x ∂T.muFlat P.sf := hf.integral ha hσ 0
  rw [hf.integral ha hν.2.1 n,he]
  exact e.decay ν hν _ _ hf.pull n

end Flows.Billiards3D.Motion
