module

public import Flows.Anosov.Visits.VisitsFixedStrong

/-! # The first width to reach a threshold -/

@[expose] public section
open Set Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Visits

/-- First contact.
Use continuity of the expansion factor over a nondegenerate compact interval. -/
theorem width_contact {a b r : ℝ} {f : ℝ → ℝ} (hab : a < b) (hr : 0 < r)
    (hf : ContinuousOn f (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < f x)
    (ha : r ≤ (b-a)*f a) :
    ∃ d ∈ Ioc a b, (∀ x ∈ Icc a d, (d-a)*f x ≤ r) ∧
      ∃ x ∈ Icc a d, r = (d-a)*f x := by
  let g := fun x => a + r / f x
  have hg : ContinuousOn g (Icc a b) :=
    continuousOn_const.add (continuousOn_const.div hf (fun x hx => (hp x hx).ne'))
  have hx : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn ⟨a,hx⟩ (continuousOn_id.sup hg)
  let d := max u (g u)
  have hud : u ≤ d := le_max_left _ _
  have hd : a < d := (lt_add_of_pos_right _ (div_pos hr (hp u hu))).trans_le (le_max_right _ _)
  have hb : d ≤ b := (hm hx).trans (max_le hab.le (by
    exact (le_sub_iff_add_le'.mp ((div_le_iff₀ (hp a hx)).mpr ha))))
  have h : ∀ x ∈ Ico a d, d ≤ g x := by
    intro x h
    have hi : d ≤ max x (g x) := hm (show x ∈ Icc a b from ⟨h.1,h.2.le.trans hb⟩)
    exact (le_max_iff.mp hi).resolve_left h.2.not_ge
  have hh : ∀ x ∈ Icc a d, (d-a)*f x ≤ r := by
    intro x hv
    have hi : Icc a d ⊆ Icc a b := Icc_subset_Icc le_rfl hb
    have hv' : x ∈ closure (Ico a d) := (closure_Ico hd.ne).symm ▸ hv
    have hl : d ≤ g x := le_on_closure (f := fun _ => d) h continuousOn_const
      (by rw [closure_Ico hd.ne]; exact hg.mono hi) hv'
    exact (le_div_iff₀ (hp x (hi hv))).mp (sub_le_iff_le_add'.mpr hl)
  exact ⟨d,⟨hd,hb⟩,hh,u,⟨hu.1,hud⟩,le_antisymm
    ((div_le_iff₀ (hp u hu)).mp (le_sub_iff_add_le'.mpr (le_max_right _ _)))
    (hh u ⟨hu.1,hud⟩)⟩

end Flows.Anosov.Visits
