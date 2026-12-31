module

public import Flows.Anosov.Passages.TransverseIntervals

/-! # From a lower bound on quarters to an upper bound on halves -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Transverse
variable {I D Q : Set ℝ} {ν : Measure ℝ} {c : ℝ}

/-- Lower bound on quarters.
Require positive relative mass for every interval of at least one quarter of the larger length. -/
def Quarter (ν : Measure ℝ) (I : Set ℝ) (c : ℝ) : Prop :=
  ∀ D Q : Set ℝ, OrdConnected D → OrdConnected Q → D ⊆ Q → Q ⊆ I →
    0 < volume.real Q → volume.real Q / 4 ≤ volume.real D → c * ν.real Q ≤ ν.real D

/-- Disjoint quarter.
Use the longer of the two remaining intervals. -/
theorem beside (hD : OrdConnected D) (hQ : OrdConnected Q) (hd : D ⊆ Q)
    (hn : D.Nonempty) (ha : BddBelow Q) (hb : BddAbove Q)
    (hs : volume.real D ≤ volume.real Q / 2) :
    ∃ R : Set ℝ, OrdConnected R ∧ R ⊆ Q ∧ Disjoint D R ∧ volume.real Q / 4 ≤ volume.real R := by
  have ha' := ha.mono hd
  have hb' := hb.mono hd
  have he := length_eq hQ (hn.mono hd) ha hb
  have hf := length_eq hD hn ha' hb'
  have hm := inside hQ (hn.mono hd)
  have hl := csInf_le_csInf ha hn hd
  have hu := csSup_le_csSup hb hn hd
  have hm' := csInf_le_csSup hn ha' hb'
  by_cases hw : volume.real Q / 4 ≤ sInf D - sInf Q
  · refine ⟨Ioo (sInf Q) (sInf D),ordConnected_Ioo,
      (Ioo_subset_Ioo le_rfl (hm'.trans hu)).trans hm,?_,?_⟩
    · exact disjoint_left.mpr fun _ hx hy => (not_lt.mpr (csInf_le ha' hx)) hy.2
    rwa [volume_real_Ioo_of_le hl]
  refine ⟨Ioo (sSup D) (sSup Q),ordConnected_Ioo,
    (Ioo_subset_Ioo (hl.trans hm') le_rfl).trans hm,?_,?_⟩
  · exact disjoint_left.mpr fun _ hx hy => (not_lt.mpr (le_csSup hb' hx)) hy.1
  rw [volume_real_Ioo_of_le hu]
  linarith

/-- Upper bound on halves.
Subtract the mass of a disjoint quarter from the larger interval. -/
theorem Quarter.upper [IsFiniteMeasure ν] (h : Quarter ν I c)
    (hI : IsCompact I) (hD : OrdConnected D) (hQ : OrdConnected Q)
    (hd : D ⊆ Q) (hq : Q ⊆ I) (hn : D.Nonempty) (hw : 0 < volume.real Q)
    (hs : volume.real D ≤ volume.real Q / 2) :
    ν.real D ≤ (1-c) * ν.real Q := by
  obtain ⟨R,hR,hr,hdis,hh⟩ := beside hD hQ hd hn (hI.bddBelow.mono hq) (hI.bddAbove.mono hq) hs
  have hm : ν.real (D ∪ R) ≤ ν.real Q := measureReal_mono (union_subset hd hr)
  rw [measureReal_union hdis hR.measurableSet] at hm
  linarith [h _ _ hR hQ hr hq hw hh]

end Flows.Anosov.Transverse
