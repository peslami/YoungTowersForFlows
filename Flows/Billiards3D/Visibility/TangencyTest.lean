import Flows.Billiards3D.Visibility.SegmentClearance
/-! # A transverse entry with no earlier contact -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Visibility
open Table Curvature Pencil Metric
local notation "X" => E3 × E3
variable {T : Table} {x y : X} {a b c : Label T} {s t : ℝ} {m : Fin T.k}

def gate (b : Label T) (x : X) := tanTau (T.ctr b.1 b.2) (T.radius b.1) x
def test (b : Label T) (x : X) := tanH (T.ctr b.1 b.2) (T.radius b.1) x

theorem gate_cont (b : Label T) : Continuous (gate b) := by
  unfold gate tanTau tanCos tanH tanPerp tanS
  fun_prop

theorem test_cont (b : Label T) : Continuous (test b) := by
  unfold test tanH tanPerp tanS
  fun_prop

theorem hit_data (hp : ‖x.2‖ = 1) (hc : T.IsCol x b.1 b.2 t) :
    gate b x = t ∧ test b x < 0 := by
  exact ⟨((hit hc).tau_explicit (T.radius_pos _) hp).2.1.symm,
    ((hit hc).tangent_iff (T.radius_pos _) hp).2.1 (by
      rw [Hit.normal,real_inner_smul_right]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (T.radius_pos _)) hc.2.2)⟩

theorem tangent_data (hp : ‖x.2‖ = 1) (hc : touch c x s)
    (hv : ⟪x.2,x.1+s • x.2-T.ctr c.1 c.2⟫ = 0) :
    -tanS (T.ctr c.1 c.2) x = s ∧ test c x = 0 ∧ gate c x = s := by
  rw [line_inner hp,real_inner_comm] at hv
  have h : tanS (T.ctr c.1 c.2) x = -s := by unfold tanS;linarith
  have e := norm_line_sq (c:=T.ctr c.1 c.2) (r:=T.radius c.1) hp s
  unfold touch at hc
  rw [hc,h] at e
  have h₁ : tanH (T.ctr c.1 c.2) (T.radius c.1) x = 0 := by nlinarith
  exact ⟨by rw [h,neg_neg],h₁,by simp [gate,tanTau,tanCos,h,h₁]⟩

theorem first_entry (hp : ‖x.2‖ = 1) (ht : 0 < gate b x) (hn : test b x < 0)
    (h : ∀ t : ℝ, 0 < t → t < gate b x → ∀ d : Label T, touch d x t → d = b) :
    T.NoTang x ∧ T.F x ∈ T.onO b := by
  have hr := T.radius_pos b.1
  unfold test at hn
  obtain ⟨n1,n2,_⟩ := entry_time hr hp hn
  have hc : T.IsCol x b.1 b.2 (gate b x) := by
    refine ⟨ht,n2,?_⟩
    rw [line_inner hp,real_inner_comm]
    have h5 : 0 < T.radius b.1 * tanCos (T.ctr b.1 b.2) (T.radius b.1) x := by
      rw [mul_tanCos hr];exact sqrt_pos.mpr (neg_pos.mpr hn)
    unfold gate tanTau
    unfold tanS at *
    linarith
  have free (t : ℝ) (ht' : 0 < t) (hlt : t < gate b x) (d : Label T) : ¬touch d x t := by
    intro hd
    obtain rfl := h t ht' hlt d hd
    exact (n1 t hlt).ne' hd
  have hh : T.HasCol x := ⟨_,_,_,hc⟩
  have he : T.tau1 x = gate b x := by
    refine le_antisymm (tau1_le hc) (le_of_not_gt fun g => ?_)
    obtain ⟨i,v,hv⟩ := isCol_tau1 hh
    exact free _ hv.1 g (i,v) hv.2.1
  constructor
  · rintro t ht' hlt ⟨i,v,hv,_⟩
    exact free _ ht' (hlt.trans_eq he) (i,v) hv
  rw [Table.F_eq hh,he]
  exact n2

end Visibility
end Flows.Billiards3D.Section.Polygon
end
