module

public import Flows.Anosov.Passages.PassageCoefficient

/-! # Compact overlaps for time one -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Passage
open Flow Flows.Anosov.Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {z : Coordinates} {η : ℝ}

section
open Box
variable (U W : Box A)

/-- Closed overlap.
Require the initial and terminal points in the prescribed closed outer boxes. -/
def Box.overlap := U.b '' (U.outerBox ∩ A.act 1 ⁻¹' W.outerBox)

/-- Compactness of the overlap.
Use continuity on the compact intersection. -/
theorem Box.compact_overlap : IsCompact (U.overlap W) :=
  (U.compact_outer.inter_right (W.compact_outer.isClosed.preimage
    (A.spatial 1).continuous)).image_of_continuousOn
    (U.b.continuousOn.mono (fun _ h => h.1.1))

/-- Domain inclusion.
The overlap belongs to the open domain of the flight map. -/
theorem Box.overlap_domain : U.overlap W ⊆ domain A U.b W.b 1 := by
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨U.b.map_source hp.1.1,?_⟩
  change A.act 1 (U.b.symm (U.b p)) ∈ W.b.source
  rw [U.b.left_inv hp.1.1]
  exact hp.2.1

/-- Nonvanishing from volume comparison.
Use the positive lower bound for the product of the two derivatives. -/
theorem Box.nonvanishing (h : Reference A V) (hz : z ∈ U.overlap W) (a : Bool) :
    0 < |coefficient a (fderiv ℝ (flight A U.b W.b 1) z)| := by
  classical
  have hd := U.overlap_domain W hz
  obtain ⟨_,_,he⟩ := product U.adapted W.adapted hd
  have hh := coefficients (flight_diff U.adapted W.adapted hd) he
  obtain ⟨p,hp,rfl⟩ := hz
  obtain ⟨l,L,hl,_,hb⟩ := h.product_bound {U,W} ⟨U,by simp⟩
  obtain ⟨J,_,hj,hb'⟩ := hb U (by simp) W (by simp) 1 p hp.1 hp.2
  have hu := mul_ne_zero_iff.mp (abs_pos.mp ((mul_pos hl hj).trans_le hb'.1))
  cases a
  · rw [hh.2]; exact abs_pos.mpr hu.2
  rw [hh.1]; exact abs_pos.mpr hu.1

end
end Flows.Anosov.Passage
