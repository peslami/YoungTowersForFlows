import Billiard3D.Setting.SingularMeasure
import Billiard3D.Coupling.Fronts

/-! # Constants -/

open Billiard3D
namespace Flows.Billiards3D.Motion

/-- Use the prescribed lower flight bound. The upper bound
can be increased without changing the mild tangency constants. -/
theorem constants {T : Table} (hT : T.FiniteHorizon) {s : ℝ} (hs : 0 < s)
    (hb : T.SepBound (4*s)) : ∃ c, T.IsConst c ∧ c.sf = s := by
  obtain ⟨c,hc⟩ := Table.exists_isConst hT
  let d : TableConst := ⟨4*s,max c.τmax (4*s),c.κ,c.c₀,c.M,by positivity,
    le_max_right _ _,c.κ_pos,c.c₀_pos⟩
  refine ⟨d,⟨hb,?_,hc.curv,hc.mild,hc.one_le_M,hc.c₀_lt_one⟩,?_⟩
  · intro x hx
    exact ⟨(hc.flight x hx).1,(hc.flight x hx).2.trans (le_max_left _ _)⟩
  · change 4*s/4 = s
    ring

end Flows.Billiards3D.Motion
