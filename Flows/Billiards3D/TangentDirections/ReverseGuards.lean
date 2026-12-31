import Flows.Billiards3D.BilateralExchange.AllDepths

/-! # Flight margins in the two time directions -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

theorem clear_reverse (w : Orbit T) (i : ℤ) (m : ℝ) :
    RefClear w.rev i m ↔ RefClear w (-i-1) m := by
  have he : -(i+1) = -i-1 := by omega
  have eq (t : ℝ) : w.rev.q i + t • w.rev.v i =
      w.q (-i-1) + (w.length (-i-1)-t) • w.v (-i-1) := by
    rw [w.v_rev]
    have h := w.flight (-i-1)
    rw [sub_add_cancel] at h
    change w.q (-i) + _ = _
    rw [h,sub_smul,smul_neg]
    abel
  unfold RefClear
  simp only [Orbit.ball_rev,he,sub_add_cancel,Orbit.length_rev,eq]
  constructor
  · intro h z hz hz' t ht
    have a := h z hz' hz (w.length (-i-1)-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    rwa [sub_sub_cancel] at a
  · intro h z hz hz' t ht
    exact h z hz' hz _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

theorem margins_reverse (w : Orbit T) (i : ℤ) (m : ℝ) :
    Margins w.rev i m ↔ Margins w (-i-1) m := by
  have iffM (v : Orbit T) (j : ℤ) : Margins v j m ↔
      m ≤ v.radius j ^ 2 * v.cosine j ^ 2 ∧
      m ≤ v.radius (j+1) ^ 2 * v.cosine (j+1) ^ 2 ∧ RefClear v j m :=
    ⟨fun h => ⟨h.start,h.finish,h.third⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  simp only [iffM,Orbit.radius,Orbit.ball_rev,Orbit.cosine_rev,clear_reverse,
    show -(i+1) = -i-1 by omega,sub_add_cancel]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

def bothMargins (w : Orbit T) (α k : ℝ) : Prop :=
  ∀ j : ℕ, Margins w j (k*scale α j) ∧ Margins w.rev j (k*scale α j)

theorem weaken_margin {m m' : ℝ} {i : ℤ} (h : Margins w i m) (hm : m' ≤ m) :
    Margins w i m' :=
  ⟨hm.trans h.start,hm.trans h.finish,fun z hz hz' r hr => hm.trans (h.third z hz hz' r hr)⟩

theorem both_to_all (ha : 0 ≤ α) (hk : 0 ≤ k) (h : bothMargins w α k) :
    allMargins w α k := by
  rintro (j|j)
  · exact (h j).1
  · rw [show Int.negSucc j = -(j:ℤ)-1 by omega]
    apply weaken_margin ((margins_reverse _ _ _).mp (h j).2)
    apply mul_le_mul_of_nonneg_left _ hk
    unfold scale
    apply exp_le_exp.mpr
    rw [Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_natCast,abs_of_nonpos (by linarith : -(j:ℝ)-1 ≤ 0),
      abs_of_nonneg (by positivity : 0 ≤ (j:ℝ))]
    nlinarith

end Flows.Billiards3D.Section.Polygon
end
