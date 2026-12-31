import Flows.Billiards3D.Visibility.Transitions
/-! # Quotient labels and the regular first collision test -/
open Set Billiard3D MeasureTheory Filter
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
local notation "X" => E3 × E3
variable {T : Table} {i j : Fin T.k} {p : X} {d e : Fin 3 → ℤ}

open Table

theorem on_lift (h : p ∈ T.onO (i,d)) (v : Fin 3 → ℤ) :
    tshift v p ∈ T.onO (i,d+v) := by
  change ‖p.1 + lattice v - T.ctr i (d+v)‖ = _
  rw [tshift_sub_ctr]
  exact h

theorem label_periodic (T : Table) (i : Fin T.k) : IsPeriodic (OnLabel T i) := by
  intro v x
  simp only [OnLabel,mem_iUnion]
  constructor
  · rintro ⟨d,h⟩
    refine ⟨d-v,?_⟩
    have e := on_lift h (-v)
    simpa only [tshift,add_assoc,← lattice_add,add_neg_cancel,lattice_zero,add_zero,sub_eq_add_neg,
      Prod.mk.eta] using e
  rintro ⟨d,h⟩
  exact ⟨d+v,on_lift h v⟩

theorem label_central (hx : p ∈ T.onO (i,0)) : p ∈ OnLabel T j ↔ i = j := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := mem_iUnion.mp h
    exact congrArg Prod.fst (onO_unique hx hv)
  rintro rfl
  exact mem_iUnion.mpr ⟨0,hx⟩

theorem regular_segment {t : ℝ} (hc : T.IsCol p j e t)
    (h : ∀ s : ℝ, 0 < s → s < t → ∀ b : Label T, T.radius b.1 < ‖p.1+s • p.2 - T.ctr b.1 b.2‖) :
    T.NoTang p ∧ T.tau1 p = t ∧ T.F p ∈ T.onO (j,e) := by
  have hh : T.HasCol p := ⟨_,_,_,hc⟩
  have he : T.tau1 p = t := by
    apply (tau1_le hc).eq_or_lt.resolve_right
    intro hlt
    obtain ⟨m,v,hm⟩ := isCol_tau1 hh
    exact (h _ hm.1 hlt (m,v)).ne' hm.2.1
  refine ⟨?_,he,?_⟩
  · rintro s hs ht ⟨m,v,hm,_⟩
    exact (h s hs (ht.trans_eq he) (m,v)).ne' hm
  change ‖(T.F p).1 - T.ctr j e‖ = T.radius j
  rw [F,post_fst hh,he]
  exact hc.2.1
end Flows.Billiards3D.Section.Polygon.Visibility
