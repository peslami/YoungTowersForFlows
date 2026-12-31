import Billiard3D.FirstEncounter.TangencyMassCore
import Flows.Billiards3D.Exchange.Band
import Flows.Billiards3D.Exchange.Foot
import Flows.Billiards3D.Exchange.Tests
import Flows.Billiards3D.Geometry.Specular
import Flows.Billiards3D.Geometry.Offset

/-! # Trigger -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}

open Motion
namespace Cutoff

local notation "X" => E3 × E3
variable {c : TableConst} {x y : X} {s A : ℝ}

variable (w : Orbit T) (i : ℤ)

/-- At a contact the separation bound applies to every other ball. -/
theorem gap (hc : T.IsConst c) {b : Fin T.k × (Fin 3 → ℤ)} (h : b ≠ w.ball i) :
    T.radius b.1 + 4*c.sf ≤ ‖w.q i - T.ctr b.1 b.2‖ := by
  have h1 := hc.sep.2 (w.ball i).1 b.1 (w.ball i).2 b.2 (Ne.symm h)
  have h2 := norm_sub_le_norm_sub_add_norm_sub
    (T.ctr (w.ball i).1 (w.ball i).2) (w.q i) (T.ctr b.1 b.2)
  rw [norm_sub_rev _ (w.q i)] at h2
  have h3 : ‖w.q i - T.ctr (w.ball i).1 (w.ball i).2‖ = T.radius (w.ball i).1 := w.sphere i
  unfold TableConst.sf
  linarith

/-- Length bounds. -/
theorem length_bounds (hc : T.IsConst c) (hf : c.sf = Section.offset T) :
    c.sf ≤ w.length i ∧ w.length i ≤ c.τmax := by
  have hm := MPos_subset_M (w.outgoing i)
  refine ⟨?_,(hc.flight _ (M_subset_Omega hm)).2⟩
  rw [hf]
  exact (Section.offset_lt hc.finiteHorizon).le.trans (Section.offset_le hm (w.hit i))

/-- Every failure of the lower bound along a flight triggers the test. -/
theorem near_ball (hc : T.IsConst c) (hf : c.sf = Section.offset T)
    (hs : 0 < s) (hs' : s ≤ c.sf) (hs₁ : s ≤ 1) (hA : 2*c.κ⁻¹+1 ≤ A)
    (h : ¬w.Far i s) : w.atSection i ∈ band T c (A*s) := by
  unfold Orbit.Far at h
  push Not at h
  obtain ⟨b,hb,hb',t,ht,he⟩ := h
  have hy := M_subset_Omega (MPos_subset_M (w.outgoing i))
  have hL := gap w (i+1) hc hb'
  rw [w.flight i] at hL
  obtain ⟨h₀,h₁,h₂⟩ := close_line hy c.sf_pos hs hs' hs₁ (gap w i hc hb) hL ht he
  have hlen := (length_bounds w i hc hf).2
  have hv := w.v_unit i
  have hq : ‖(flow0 t (w.col i)).1 - (w.atSection i).1‖ ≤ c.τmax := by
    rw [w.shifted hc.finiteHorizon,← hf]
    change ‖w.q i + t • w.v i - (w.q i + c.sf • w.v i)‖ ≤ _
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [ht.1,ht.2,(length_bounds w i hc hf).1,c.sf_pos]
  refine ⟨w.in_model hc.finiteHorizon i,b.1,b.2,?_,?_⟩
  · rw [norm_sub_rev] at hq
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hq he.le).trans ?_)
    unfold R
    linarith [hc.radius_le b.1]
  rw [w.shifted hc.finiteHorizon,← hf,tanH_flow0 hy.2.1,tanS_flow0 hy.2.1]
  refine ⟨h₂.trans (mul_le_mul_of_nonneg_right (by linarith [hc.radius_le b.1]) hs.le),?_,by linarith⟩
  change T.tau1 (w.col i) ≤ c.τmax at hlen
  linarith [c.sf_pos,T.radius_pos b.1]

end Cutoff
end Flows.Billiards3D.Section
