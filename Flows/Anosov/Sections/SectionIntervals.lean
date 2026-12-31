module

public import Flows.Anosov.Sections.SectionBranches

/-! # Closed return intervals in a flow box -/

@[expose] public section
open Set Function
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {J S : Set ℝ} {ε a d : ℝ}

namespace ReturnBranch
variable (P : A.ReturnBranch b (Icc a d) J S)
    (h : A.TwoSided b (Icc a d) J ε)
include P h

/-- Closed interval. The continuous image
is connected and compact, and the two endpoints map to distinct points. -/
theorem closed_interval (had : a < d) (hj : J.Nonempty) :
    ∃ l u : ℝ, l < u ∧ S = Icc l u := by
  have hc : IsCompact S := P.image ▸ (isCompact_Icc.image_of_continuousOn P.future)
  have hi : IsConnected S := P.image ▸ (isConnected_Icc had.le).image _ P.future
  have e := eq_Icc_csInf_csSup_of_connected_bdd_closed hi hc.bddBelow hc.bddAbove hc.isClosed
  have hm : MapsTo P.B (Icc a d) (Icc (sInf S) (sSup S)) := by
    exact fun _ hx => (P.image.trans e).subset (mem_image_of_mem P.B hx)
  have ha := left_mem_Icc.mpr had.le
  have hd := right_mem_Icc.mpr had.le
  refine ⟨_,_,lt_of_not_ge fun hle => had.ne (P.injective h hj ha hd ?_),e⟩
  exact le_antisymm ((hm ha).2.trans (hle.trans (hm hd).1))
    ((hm hd).2.trans (hle.trans (hm ha).1))

/-- Homeomorphism onto the full interval.
The direction of the homeomorphism is the forward return. -/
theorem homeomorphism (hj : J.Nonempty) :
    ∃ F : S ≃ₜ Icc a d, ∀ x : S, P.B (F x) = x.val := by
  let f : Icc a d → S := fun z => ⟨P.B z,P.image.subset (mem_image_of_mem P.B z.property)⟩
  have hf : Bijective f := by
    constructor
    · exact fun x y e => Subtype.ext (P.injective h hj x.property y.property (congrArg Subtype.val e))
    intro x
    have hx := P.image.symm.subset x.property
    obtain ⟨z,hz,he⟩ := hx
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  let e := Equiv.ofBijective f hf
  have hc : Continuous e := (continuousOn_iff_continuous_domRestrict.mp P.future).subtype_mk _
  exact ⟨hc.homeoOfEquivCompactToT2.symm,fun x => congrArg Subtype.val (e.apply_symm_apply x)⟩

end ReturnBranch

/-- Return strips. Index by the actual
horizontal domains to avoid multiplicities in the choice of past. -/
def returnStrips (A : Flow M) (b : Chart M) (I J : Set ℝ) : Set (Set ℝ) :=
  {S | Nonempty (A.ReturnBranch b I J S)}

namespace TwoSided
variable (h : A.TwoSided b (Icc a d) J ε)
include h

/-- Disjointness including endpoints. -/
theorem disjoint_strips (hj : J.Nonempty) :
    (A.returnStrips b (Icc a d) J).PairwiseDisjoint id := by
  rintro S ⟨P⟩ R ⟨Q⟩ hne
  exact Set.disjoint_left.mpr fun _ hx hz => hne (P.coincide Q h hj hx hz).2.2

/-- Countability of the strips. -/
theorem countable_strips (had : a < d) (hj : J.Nonempty) :
    (A.returnStrips b (Icc a d) J).Countable := by
  apply (h.disjoint_strips hj).countable_of_nonempty_interior
  rintro S ⟨P⟩
  obtain ⟨l,u,hlt,rfl⟩ := P.closed_interval h had hj
  rw [id,interior_Icc]
  exact nonempty_Ioo.mpr hlt

end TwoSided
end Flows.Anosov.Flow
