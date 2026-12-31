import Flows.Billiards3D.LocalErgodicity.CollisionChains
/-! # A conull invariant core in the central representatives -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Patch
open ChartFlux Pencil Metric Curvature Grid
local notation "Z" => Plane × Plane
local notation "X" => E3 × E3
variable {T : Table} {m : Fin T.k} {F G : Frame} {z y : Z} {V W : Set (Z)}
  {e d h K α ε L U : ℝ} {n k : ℕ} {Y : Set (X)}
local notation "sectionMass" => T.muFlat (offset T)
open Passage
variable {x : Positions} {a : ℕ → Orbit T} {w : Word T} {p : X}

open Table
def Central (T : Table) : Set (X) := ⋃ i, T.onO (i,0)

theorem central_ae (_hT : T.FiniteHorizon) : ∀ᵐ p ∂T.mu, p ∈ Central T := by
  refine Measure.ae_smul_measure ?_ _
  rw [cellMeasure,Measure.ae_sum_iff]
  intro i
  exact (ae_outO (i,0)).mono fun p hp => mem_iUnion.mpr ⟨i,hp.2⟩

/-- Every signed shift has a representative in the prescribed set, with
the lattice translate fixed by the new central scatterer. -/
theorem invariant_core (hT : T.FiniteHorizon)
    (hm : MeasurableSet Y) (hy : ∀ᵐ x ∂T.mu, x ∈ Y) :
    ∃ S ⊆ Y ∩ Central T, MeasurableSet S ∧ (∀ᵐ p ∂T.mu, p ∈ S) ∧
      (∀ p ∈ S, ∃ w : Orbit T, w.col 0 = p) ∧
      ∀ w : Orbit T, w.col 0 ∈ S → ∀ i : ℤ, tshift (-(w.ball i).2) (w.col i) ∈ S := by
  let f : (X) → (X) := flow0 (offset T)
  let A := f '' (Y ∩ Central T)
  have ha : MeasurableSet A := (shift_emb _).measurableSet_image'
    (hm.inter (MeasurableSet.iUnion fun _ => measurableSet_onO _))
  have hf : ∀ᵐ x ∂sectionMass, x ∈ Hopf.copies A := by
    rw [muFlat_eq (offset_separation hT) (offset_lt hT),(shift_emb _).ae_map_iff]
    filter_upwards [hy,central_ae hT] with p hp hc
    exact mem_iUnion.mpr ⟨0,by simpa [tshift,lattice_zero] using
      (show f p ∈ A from mem_image_of_mem _ ⟨hp,hc⟩)⟩
  let B := sectionCore T (Hopf.copies A)
  have hb := sectionCore_ae hT (Hopf.copies_meas ha) (Hopf.copies_periodic A) hf
  rw [muFlat_eq (offset_separation hT) (offset_lt hT),(shift_emb _).ae_map_iff] at hb
  refine ⟨(Y ∩ Central T) ∩ f ⁻¹' B,inter_subset_left,
    (hm.inter (MeasurableSet.iUnion fun _ => measurableSet_onO _)).inter
      ((sectionCore_meas hT (Hopf.copies_meas ha)).preimage (continuous_flow0 _).measurable),
    (hy.and (central_ae hT)).and hb,?_,?_⟩
  · rintro p ⟨_,⟨w,hw⟩,_⟩
    rw [w.shifted hT] at hw
    exact ⟨w,(shift_emb _).injective hw⟩
  intro w hw i
  have h : w.atSection 0 ∈ B := by rw [w.shifted hT];exact hw.2
  have g := sectionCore_shift hT h i
  rw [sectionIterate_eq hT,w.shifted hT] at g
  obtain ⟨d,hd⟩ := mem_iUnion.mp (sectionCore_sub hT g)
  change tshift d (flow0 (offset T) (w.col i)) ∈ A at hd
  rw [← flow0_tshift] at hd
  have he := (shift_emb _).injective.mem_set_image.mp hd
  obtain ⟨l,hl⟩ := mem_iUnion.mp he.2
  have e : (w.translate d).ball i = (l,0) := Table.obstacle_unique ((w.translate d).sphere i) hl
  rw [Orbit.translate_ball,Orbit.move] at e
  have ed : d = -(w.ball i).2 := by
    have := congrArg Prod.snd e
    change (w.ball i).2 + d = 0 at this
    exact eq_neg_of_add_eq_zero_right this
  rw [← ed]
  refine ⟨he,?_⟩
  change flow0 (offset T) (tshift d (w.col i)) ∈ B
  rw [flow0_tshift]
  exact (sectionCore_periodic hT (Hopf.copies_periodic A) d _).mpr g

end Patch
end Flows.Billiards3D.Section.Polygon
end
