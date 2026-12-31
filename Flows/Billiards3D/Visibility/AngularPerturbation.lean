import Flows.Billiards3D.Visibility.TangencyTest
/-! # The two sides of a tangent direction at a fixed departure point -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Visibility
open Table Curvature Pencil Metric
local notation "X" => E3 × E3
variable {T : Table} {x y : X} {a b c : Label T} {s t : ℝ} {m : Fin T.k}

def aim (x : X) (p : E3) := (x.1,direct p)

theorem aim_self (hp : ‖x.2‖ = 1) : aim x x.2 = x := by simp [aim,direct,hp]

theorem aim_diff (hp : ‖x.2‖ = 1) : DifferentiableAt ℝ (aim x) x.2 :=
  ((hasFDerivAt_const (𝕜:=ℝ) x.1 x.2).prodMk (direct_diff (norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero))).hasFDerivAt).differentiableAt

theorem aim_rank (hp : ‖x.2‖ = 1) (hs : 0 < s) (hc : touch c x s)
    (hv : ⟪x.2,x.1+s • x.2-T.ctr c.1 c.2⟫ = 0) :
    fderiv ℝ (test c ∘ aim x) x.2 ≠ 0 := by
  obtain ⟨he,hg,_⟩ := tangent_data hp hc hv
  have hr : Regular s [] x := .nil _
  obtain ⟨u,hu,_,hd⟩ := hr.angular hs hp he.ge (T.radius_pos _) hg
  have hh := (signed_deriv hp (T.ctr c.1 c.2) (T.radius c.1) 0).1
  have hn := norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
  have ha : fderiv ℝ (aim x) x.2 u = (0,u) := by
    have h := (hasFDerivAt_const (𝕜:=ℝ) x.1 x.2).prodMk (direct_diff hn).hasFDerivAt
    have e := dir_apply hn (y:=u) (by simpa [direct,hp] using hu)
    rw [hp,one_smul] at e
    change fderiv ℝ (fun p => (x.1,direct p)) x.2 u = _
    rw [h.fderiv,ContinuousLinearMap.prod_apply,e]
    rfl
  have ht : DifferentiableAt ℝ (test c) (aim x x.2) := by rw [aim_self hp];exact hh
  intro hz
  have h := DFunLike.congr_fun hz u
  rw [fderiv_comp _ ht (aim_diff hp),ContinuousLinearMap.comp_apply,ha,aim_self hp] at h
  change 2*s*T.radius c.1 ≤ fderiv ℝ (test c) x (0,u) at hd
  rw [h] at hd
  exact (not_le_of_gt (mul_pos (mul_pos (by norm_num) hs) (T.radius_pos _))) hd

theorem both_signs (hp : ‖x.2‖ = 1) (hs : 0 < s) (hc : touch c x s)
    (hv : ⟪x.2,x.1+s • x.2-T.ctr c.1 c.2⟫ = 0) :
    (∃ᶠ p in 𝓝 x.2, 0 < test c (aim x p)) ∧
    (∃ᶠ p in 𝓝 x.2, test c (aim x p) < 0) := by
  have h := aim_rank hp hs hc hv
  have he : (test c ∘ aim x) x.2 = 0 := by
    rw [Function.comp_apply,aim_self hp];exact (tangent_data hp hc hv).2.1
  constructor
  · intro hn
    apply h
    apply IsLocalMax.fderiv_eq_zero
    filter_upwards [hn] with p hp'
    exact (not_lt.mp hp').trans_eq he.symm
  intro hn
  apply h
  apply IsLocalMin.fderiv_eq_zero
  filter_upwards [hn] with p hp'
  exact he.trans_le (not_lt.mp hp')

end Visibility
end Flows.Billiards3D.Section.Polygon
end
