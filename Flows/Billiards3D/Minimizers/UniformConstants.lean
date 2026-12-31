import Flows.Billiards3D.Minimizers.Margins
import Flows.Billiards3D.Minimizers.IncidenceDecay

/-! # Uniform choice of constants for physical flights -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {w u : Orbit T} {x : Positions} {l r i : ℤ} {n : ℕ}

/-- Only the reference legs in the finite interval are tested. -/
def Guarded (w : Orbit T) (l r : ℤ) (α k : ℝ) : Prop :=
  ∀ i ∈ Ico l r, Margins w i (k * scale α i)

/-- Estimates after choosing the safety multiplier and shrinking the chart scale. -/
theorem guarded_window (d : Control T) {e H : ℝ} (he : 0 < e) (hH : 0 < H) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ α : ℝ, 0 < α → α ≤ speedRate d →
    ∃ K : ℝ, 1 ≤ K ∧ ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      H*h ≤ e/4 ∧
      ∀ (w : Orbit T) (x : Positions) (l r : ℤ),
        Weighted w x l r (speedRate d) (H*h) → Guarded w l r α (K*h) →
        ∀ i ∈ Ico l r, LegControl w x i (Q*h*scale (speedRate d) i) (K*h*scale α i) := by
  obtain ⟨A,hA,hdec⟩ := decay d
  obtain ⟨C,ε,hC,hε,hclear⟩ := clear_leg d
  let Q := A*H
  have hHQ : H ≤ Q := le_mul_of_one_le_left hH.le hA
  have hQ := hH.trans_le hHQ
  refine ⟨Q,hQ,fun α hα hs => ?_⟩
  let Z := max C (4*d.R^2)
  have hZ : 1 ≤ Z := hC.trans (le_max_left _ _)
  let K := max 1 (Z*Q)
  have hK : 1 ≤ K := le_max_left _ _
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hqk : Q ≤ K := (le_mul_of_one_le_left hQ.le hZ).trans (le_max_right _ _)
  let η := min (e/4) (min ε (ε^2))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨K,hK,η/K,div_pos hη hk,fun h hh hh' => ?_⟩
  have hsmall : K*h ≤ η := (le_div_iff₀' hk).mp hh'
  refine ⟨(mul_le_mul_of_nonneg_right (hHQ.trans hqk) hh.le).trans
    (hsmall.trans (min_le_left _ _)),?_⟩
  intro w x l r hw hg i hi
  let D := Q*h*scale (speedRate d) i
  let m := K*h*scale α i
  have hsc : scale (speedRate d) i ≤ scale α i := by
    unfold scale
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) (abs_nonneg _))
  have hs1 : scale α i ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (abs_nonneg _))
  have hD : 0 < D := mul_pos (mul_pos hQ hh) (scale_pos _ _)
  have hm : 0 < m := mul_pos (mul_pos hk hh) (scale_pos _ _)
  have hupper : m ≤ min ε (ε^2) :=
    (mul_le_of_le_one_right (mul_pos hk hh).le hs1).trans
      (hsmall.trans (min_le_right _ _))
  have hz : Z*D ≤ m := by
    rw [show Z*D = Z*Q*h*scale (speedRate d) i by unfold D; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)
      hsc (scale_pos _ _).le (mul_pos hk hh).le
  have hforce := (mul_le_mul_of_nonneg_right (le_max_right C (4*d.R^2)) hD.le).trans hz
  have hsq : D ≤ ε^2 := (le_mul_of_one_le_left hD.le hZ).trans
    (hz.trans (hupper.trans (min_le_right _ _)))
  obtain ⟨hp,hv,ha,hb⟩ := hdec w x l r i (H*h) (mul_pos hH hh).le hw hi
  rw [← mul_assoc A H h] at hp hv ha hb
  have g := hg i hi
  obtain ⟨h₁,h₁'⟩ := control_vertex d hε hD.le hsq hforce g.start ha
  obtain ⟨h₂,h₂'⟩ := control_vertex d hε hD.le hsq hforce g.finish hb
  obtain ⟨δ,hδ⟩ := T.exists_sepBound
  have hlen := hδ.1.trans_le (leg hδ (hw.near i ⟨hi.1,hi.2.le⟩)
    (hw.near (i+1) ⟨by have := hi.1; omega,by have := hi.2; omega⟩))
  exact ⟨hlen,hv,hp,⟨hv.trans h₁,hv.trans h₂⟩,hclear w x i D m h₁' h₂' hv hp
    ((mul_le_mul_of_nonneg_right (le_max_left C (4*d.R^2)) hD.le).trans hz)
    hm (hupper.trans (min_le_left _ _)) g.third⟩

end Flows.Billiards3D.Section.Polygon
end
