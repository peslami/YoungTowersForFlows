module

public import Flows.Anosov.Passages.TransverseIntervalBounds

/-! # Nested intervals and their lengths -/

@[expose] public section
open MeasureTheory Set Real
noncomputable section
namespace Flows.Anosov.Transverse
variable {D Q : Set ℝ} {a b : ℝ}

/-- Interior between the endpoints.
Use order connectedness between points on either side. -/
theorem inside (h : OrdConnected Q) (hn : Q.Nonempty) :
    Ioo (sInf Q) (sSup Q) ⊆ Q := by
  intro x hx
  obtain ⟨y,hy,hy'⟩ := exists_lt_of_csInf_lt hn hx.1
  obtain ⟨z,hz,hz'⟩ := exists_lt_of_lt_csSup hn hx.2
  exact h.out hy hz ⟨hy'.le,hz'.le⟩

/-- Endpoint inclusion.
Every point lies between the infimum and the supremum. -/
theorem endpoints (ha : BddBelow Q) (hb : BddAbove Q) :
    Q ⊆ Icc (sInf Q) (sSup Q) :=
  fun _ hx => ⟨csInf_le ha hx,le_csSup hb hx⟩

/-- Length from the two bounding intervals.
Open and closed intervals with the same endpoints have equal length. -/
theorem length_between (h : a ≤ b) (hu : Ioo a b ⊆ Q) (hv : Q ⊆ Icc a b) :
    volume.real Q = b-a := by
  have hf : volume (Icc a b) ≠ ⊤ := (isCompact_Icc.measure_lt_top).ne
  exact le_antisymm ((measureReal_mono hv hf).trans_eq (volume_real_Icc_of_le h))
    ((volume_real_Ioo_of_le h).symm.trans_le
      (measureReal_mono hu (measure_ne_top_of_subset hv hf)))

/-- Length from the extrema.
Apply the two inclusions for the given interval. -/
theorem length_eq (h : OrdConnected Q) (hn : Q.Nonempty)
    (ha : BddBelow Q) (hb : BddAbove Q) :
    volume.real Q = sSup Q-sInf Q :=
  length_between (csInf_le_csSup hn ha hb) (inside h hn) (endpoints ha hb)

/-- Positive length.
Use a nonempty open ball in the interior. -/
theorem length_pos (h : (interior D).Nonempty) (ha : BddBelow D) (hb : BddAbove D) :
    0 < volume.real D := by
  have hp := isOpen_interior.measure_pos volume h
  have hf : volume D ≠ ⊤ :=
    measure_ne_top_of_subset (endpoints ha hb) isCompact_Icc.measure_lt_top.ne
  exact ENNReal.toReal_pos (hp.trans_le (measure_mono interior_subset)).ne' hf

/-- Intermediate interval of half length.
Choose an interval containing the smaller one and contained in the larger one. -/
theorem half (hD : OrdConnected D) (hQ : OrdConnected Q) (hd : D ⊆ Q)
    (hn : D.Nonempty) (ha : BddBelow Q) (hb : BddAbove Q)
    (hs : volume.real D ≤ volume.real Q / 2) :
    ∃ R : Set ℝ, OrdConnected R ∧ D ⊆ R ∧ R ⊆ Q ∧ volume.real R = volume.real Q / 2 := by
  have ha' := ha.mono hd
  have hb' := hb.mono hd
  let r := volume.real Q / 2
  let a := max (sInf Q) (sSup D-r)
  have hr : 0 ≤ r := div_nonneg measureReal_nonneg (by norm_num)
  have hl : sInf Q ≤ a := le_max_left _ _
  have hm : a ≤ sInf D := max_le (csInf_le_csInf ha hn hd)
    (sub_le_comm.mp (by rwa [← length_eq hD hn ha' hb']))
  have hu : sSup D ≤ a+r := sub_le_iff_le_add.mp (le_max_right _ _)
  have hv : a+r ≤ sSup Q := by
    rw [← le_sub_iff_add_le]
    have he := length_eq hQ (hn.mono hd) ha hb
    unfold a
    apply max_le <;> unfold r <;> linarith [csSup_le_csSup hb hn hd,show 0 ≤ volume.real Q from measureReal_nonneg]
  refine ⟨Q ∩ Icc a (a+r),hQ.inter ordConnected_Icc,
    fun x hx => ⟨hd hx,hm.trans (csInf_le ha' hx),(le_csSup hb' hx).trans hu⟩,
    inter_subset_left,?_⟩
  exact (length_between (Q := Q ∩ Icc a (a+r)) (le_add_of_nonneg_right hr)
    (fun _ hx => ⟨inside hQ (hn.mono hd) ⟨hl.trans_lt hx.1,hx.2.trans_le hv⟩,
      hx.1.le,hx.2.le⟩) inter_subset_right).trans (add_sub_cancel_left _ _)

end Flows.Anosov.Transverse
