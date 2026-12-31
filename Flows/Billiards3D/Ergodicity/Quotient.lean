import Flows.Billiards3D.Ergodicity.AllPowers
import Mathlib.Dynamics.Ergodic.Ergodic

/-! # The lattice quotient of the collision map -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Visibility
open Table Curvature Pencil Metric
local notation "X" => E3 × E3
variable {T : Table} {x y : X} {a b c : Label T} {s t : ℝ} {m : Fin T.k}

/-- Ambient coordinates modulo deck translations. The projected measure
is supported on collision representatives. -/
def latticeSetoid : Setoid (X) where
  r x y := ∃ d, tshift d x = y
  iseqv := by
    refine ⟨fun x => ⟨0,by simp [tshift,lattice_zero]⟩,?_,?_⟩
    · rintro x _ ⟨d,rfl⟩
      exact ⟨-d,by simp [tshift,add_assoc,← lattice_add,lattice_zero]⟩
    · rintro x _ _ ⟨d,rfl⟩ ⟨e,rfl⟩
      exact ⟨d+e,by simp [tshift,lattice_add,add_assoc]⟩

abbrev Cell := Quotient latticeSetoid
def projectCell : (X) → Cell := Quotient.mk latticeSetoid
theorem proj_meas : Measurable projectCell := measurable_quotient_mk''

def collisionMap (T : Table) : Cell → Cell :=
  Quotient.lift (projectCell ∘ T.F) (by
    rintro x _ ⟨d,rfl⟩
    apply Quotient.sound
    exact ⟨d,(Table.F_tshift d x).symm⟩)

def cellMass (T : Table) := T.mu.map projectCell

theorem proj_iter (T : Table) (n : ℕ) (x : X) :
    (collisionMap T)^[n] (projectCell x) = projectCell (T.F^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']; rfl

theorem periodic_preimage (S : Set Cell) : IsPeriodic (projectCell ⁻¹' S) := by
  intro d x
  have he : projectCell x = projectCell (tshift d x) := Quotient.sound (s := latticeSetoid) ⟨d,rfl⟩
  simp only [mem_preimage,he]

theorem descend {A : Set (X)} (hm : MeasurableSet A) (hp : IsPeriodic A) :
    ∃ S : Set Cell, MeasurableSet S ∧ projectCell ⁻¹' S = A := by
  have he : projectCell ⁻¹' (projectCell '' A) = A := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨d,rfl⟩ := Quotient.exact (s := latticeSetoid) h
      exact (hp d y).mpr hy
    · exact fun h => ⟨x,h,rfl⟩
  exact ⟨_,measurableSet_quotient.mpr (show MeasurableSet (projectCell ⁻¹' (projectCell '' A))
    from he.symm ▸ hm),he⟩

theorem preserving (hT : T.FiniteHorizon) :
    MeasurePreserving (collisionMap T) (cellMass T) (cellMass T) := by
  have h : Measurable (collisionMap T) :=
    measurable_from_quotient.mpr (proj_meas.comp Table.measurable_F)
  refine ⟨h,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply h hs,cellMass,Measure.map_apply proj_meas (h hs),
    Measure.map_apply proj_meas hs]
  exact Table.mu_preimage_F hT (hs.preimage proj_meas) (periodic_preimage s)

theorem ergodic_iterate (hT : T.FiniteHorizon) {n : ℕ} (hn : 0 < n) :
    Ergodic ((collisionMap T)^[n]) (cellMass T) := by
  apply Ergodic.of_preimage_eq ((preserving hT).iterate n)
  intro S hs he
  have hi : T.F^[n] ⁻¹' (projectCell ⁻¹' S) = projectCell ⁻¹' S := by
    ext x
    simp only [mem_preimage,← proj_iter]
    exact Set.ext_iff.mp he _
  have := Table.isProbabilityMeasure_mu hT
  have hm : IsProbabilityMeasure (cellMass T) := ⟨by rw [cellMass,Measure.map_apply proj_meas MeasurableSet.univ,preimage_univ,measure_univ]⟩
  rw [eventuallyEmptyOrUniv_iff]
  have h := all_powers hT hn (hs.preimage proj_meas) (periodic_preimage S) (by rw [hi])
  rw [← Measure.map_apply proj_meas hs] at h
  rcases h with h|h
  · exact Or.inr (ae_iff.mpr (by simpa [cellMass] using h))
  · left
    apply ae_iff.mpr
    change cellMass T Sᶜ = 0
    rw [measure_compl hs (measure_ne_top _ _),measure_univ,show cellMass T S = 1 from h,tsub_self]

end Visibility
end Flows.Billiards3D.Section.Polygon
end
