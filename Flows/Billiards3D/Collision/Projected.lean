import Flows.Billiards3D.Collision.MotionClasses
import Flows.Billiards3D.Exchange.Size
import Flows.Billiards3D.Collision.SectionEstimates

/-! # Projected -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}

open Motion Collision
variable {P : Params} {w : WParams} {N : ℕ} {B C θ : ℝ}

/-- The cutoff of Lemma 20.2 lies in the slab of Lemma 20.5(i). -/
theorem class_integral (hT : T.FiniteHorizon)
    (e : Estimates T P w B N (Cutoff.D P.toTableConst (Cutoff.scale P.toTableConst)) C θ)
    {μ : Measure (Phase T)} (hμ : μ ∈ sectionClass hT P w B N)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    (∫ p, Cutoff.test hT P.toTableConst (Cutoff.scale P.toTableConst) s p ∂μ) ≤ C*s := by
  obtain ⟨ν,hν,rfl⟩ := hμ
  obtain ⟨hm,hb,_⟩ := Cutoff.regularity hT P.toTableConst hs.1
  rw [integral_map (project_meas hT).aemeasurable hm.aestronglyMeasurable]
  refine e.strip ν hν s hs.1 _ (hm.comp (project_meas hT)) ?_
  intro x hx
  refine ⟨hb _,fun hn => ?_⟩
  by_contra he
  have hy := physical_omega (sigma_subset_Omega P.sf_pos.le hx)
  obtain ⟨i,z,_,hh,hl,hu⟩ := Cutoff.support hT hy hs.1 hs.2.le
    (show Cutoff.test hT P.toTableConst (Cutoff.scale P.toTableConst) s (project hT x) ≠ 0 from he)
  exact hn ⟨i,z,hh,hl,hu⟩

/-- The three estimates of Lemma 20.5 for the same class,
the same return map and the same tests as Lemma 20.2. -/
structure Projected (hT : T.FiniteHorizon) (P : Params) (w : WParams) (B : ℝ) (N : ℕ)
    (C θ : ℝ) (f : ℝ → Phase T → ℝ) : Prop where
  offset_eq : P.sf = Section.offset T
  constant : 1 ≤ C
  rate : θ ∈ Ioo (0:ℝ) 1
  section_eq : sectionSet hT P = surface (periodic hT)
  step : ∀ (u : Orbit T) (i : ℤ),
    sectionMap hT P (u.point (periodic hT) i) = u.point (periodic hT) (i+1)
  clearance : ∃ K : ℝ, Cutoff.Bounds hT K f
  unit : ∀ μ ∈ sectionClass hT P w B N,
    μ univ = 1 ∧ ∀ᵐ p ∂μ, p ∈ surface (periodic hT)
  source : Representation (flat (periodic hT)) (sectionClass hT P w B N)
  strip : ∀ μ ∈ sectionClass hT P w B N, ∀ s ∈ Ioo (0:ℝ) 1, (∫ p, f s p ∂μ) ≤ C*s
  decay : ∀ μ ∈ sectionClass hT P w B N, ∀ g L, Motion.Test hT P g L → ∀ n : ℕ,
    |∫ p, g ((sectionMap hT P)^[n] p) ∂μ - ∫ p, g p ∂flat (periodic hT)| ≤ C * θ ^ n * L
  recover : ∀ μ ∈ sectionClass hT P w B N, ∀ (g : Phase T → ℝ) (H ε : ℝ),
    1 ≤ H → 0 < ε → (∀ p ∈ surface (periodic hT), ε ≤ g p ∧ g p ≤ 1) →
    (∀ p ∈ surface (periodic hT), ∀ q ∈ surface (periodic hT), |g p - g q| ≤ H * dist p q) →
    ∀ n : ℕ, C * (1 + Real.log H + Real.log ε⁻¹) ≤ n →
      (sectionWeight μ g).map (sectionMap hT P)^[n] ∈ sectionClass hT P w B N

/-- For Lemma 20.5. The only additional input to the projected estimates is
qualitative mixing of the collision map. -/
theorem projected_estimates (hT : T.FiniteHorizon) (hm : T.Mixing)
    {γ : ℝ} (hγ : 0 < γ) (hu : γ < 1/2) :
    ∃ (P : Params) (w : WParams) (B : ℝ) (N : ℕ) (C θ : ℝ) (f : ℝ → Phase T → ℝ),
      P.γ = γ ∧ Projected hT P w B N C θ f := by
  obtain ⟨P,w,k,A,B,N,hf,hg,h,_,est⟩ := section_estimates T hT hm hγ hu
  obtain ⟨C,hC,θ,hp,ht,e⟩ := est _ (Cutoff.positive_D P.toTableConst)
  have hs : sectionSet hT P = surface (periodic hT) := by rw [sectionSet,hf]; rfl
  have he : sectionMeasure hT P = flat (periodic hT) := by rw [sectionMeasure,hf]; rfl
  refine ⟨P,w,B,N,C,θ,Cutoff.test hT P.toTableConst (Cutoff.scale P.toTableConst),hg,
    hf,hC,⟨hp,ht⟩,hs,?_,Cutoff.size hT h.adm.const hf,?_,?_,?_,?_,?_⟩
  · intro u i
    have hx : u.atSection i ∈ T.Sigma P.sf := by rw [hf]; exact u.on_section _
    change sectionMap hT P (project hT (u.atSection i)) = project hT (u.atSection (i+1))
    rw [map_project hT hx,hf,u.shifted_step hT]
  · rw [← hs]
    exact fun _ hμ => section_unit h.adm hμ
  · rw [← he]
    exact section_representation hT e.source
  · exact fun _ hμ _ hs => class_integral hT e hμ hs
  · rw [← he]
    exact fun _ hμ _ _ hg n => section_decay hT h.adm e hμ hg n
  · rw [← hs]
    exact fun _ hμ _ _ _ hH hε hb hl n hn => section_recover hT h.adm e hμ hH hε hb hl n hn

end Flows.Billiards3D.Section
