import Flows.Billiards3D.Landing.FrontSum

/-! # Summing the boundary costs -/

open Billiard3D MeasureTheory Set Filter Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion
variable {T : Table} {ℓ : StdPair} {G : Coll} {s : G.ι → ℝ}

/-- Total cost of a family.
The boundary functional may be unbounded on individual descendants. -/
theorem family_cost {P : Params} {R : ℝ} (hg : P.IsGenFamily G)
    (hr : 0 ≤ R) (hb : G.bdry ≤ ENNReal.ofReal R) :
    ∃ b : ℝ, b ≤ 1+R ∧ HasSum (fun i => G.p i * (1+(G.pair i).bdry)) b := by
  have hn (i) := (hg.pair i).bdry_nonneg
  have hp (i) := (G.p_pos i).le
  let w := fun i => G.p i * (G.pair i).bdry
  have hw i : 0 ≤ w i := mul_nonneg (hp i) (hn i)
  have he : ∑' i, ENNReal.ofReal (w i) = G.bdry := by
    unfold Coll.bdry Coll.sum w
    exact tsum_congr fun i => ENNReal.ofReal_mul (hp i)
  have hs : Summable w := by
    have h := ENNReal.summable_toReal (he.trans_le hb |>.trans_lt ENNReal.ofReal_lt_top).ne
    simpa only [ENNReal.toReal_ofReal (hw _)] using h
  have hu := (ENNReal.ofReal_le_ofReal_iff hr).mp
    ((ENNReal.ofReal_tsum_of_nonneg hw hs).trans_le (he.trans_le hb))
  refine ⟨1+∑' i, w i,add_le_add le_rfl hu,?_⟩
  obtain ⟨_,hm⟩ := hg
  exact (hm.add hs.hasSum).congr_fun fun i => by simp [w,mul_add]

end Flows.Billiards3D.Front
