import Flows.Billiards3D.Visibility.Transitions
import Flows.Billiards3D.Connectivity.FluxSupport
/-! # Persistence of clearance along a bounded segment
The local finiteness argument adapts Table.isClosed_others to any excluded family. -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Visibility
open Table Curvature Pencil Metric
local notation "X" => E3 × E3
variable {T : Table} {x y : X} {a b c : Label T} {s t : ℝ} {m : Fin T.k}

def touch (b : Label T) (x : X) (s : ℝ) :=
  ‖x.1 + s • x.2 - T.ctr b.1 b.2‖ = T.radius b.1

theorem tube (D : Set (Label T)) (f : (X) → ℝ) (hf : Continuous f)
    (ht : 0 < f x) (hg : ∀ t ∈ Icc 0 (f x), ∀ d : Label T, touch d x t → d ∈ D) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 (f y), ∀ d : Label T, touch d y t → d ∈ D := by
  let U := ⋃ b : {b : Label T // b ∉ D}, sphere (T.ctr b.1.1 b.1.2) (T.radius b.1.1)
  have hc : IsClosed U := by
    refine LocallyFinite.isClosed_iUnion (fun y => ⟨ball y 1, ball_mem_nhds y one_pos, ?_⟩)
      fun _ => isClosed_sphere
    refine Set.Finite.of_finite_image (f := Subtype.val)
      ((T.finite_near y fun j => T.radius j + 1).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨jv, ⟨y', hy', hb⟩, rfl⟩
    rw [mem_sphere, dist_eq_norm] at hy'
    rw [mem_ball, dist_eq_norm] at hb
    have : y - T.ctr jv.1.1 jv.1.2 = (y' - T.ctr jv.1.1 jv.1.2) - (y' - y) := by abel
    show ‖y - T.ctr jv.1.1 jv.1.2‖ ≤ T.radius jv.1.1 + 1
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have hu : ∀ᶠ y in 𝓝 x, ∀ θ ∈ Icc (0:ℝ) 1, y.1 + (θ*f y) • y.2 ∉ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ => ?_
    have hcont : Continuous fun p : (X) × ℝ => p.1.1 + (p.2*f p.1) • p.1.2 := by fun_prop
    refine hcont.continuousAt.eventually (hc.isOpen_compl.mem_nhds ?_)
    intro hmem
    obtain ⟨d,hd⟩ := mem_iUnion.mp hmem
    rw [mem_sphere,dist_eq_norm] at hd
    exact d.2 (hg _ ⟨mul_nonneg hθ.1 ht.le,mul_le_of_le_one_left ht.le hθ.2⟩ _ hd)
  filter_upwards [hu,hf.continuousAt.eventually_const_lt ht] with y hy hp t hh d hd
  by_contra h
  have e := hy (t/f y) ⟨div_nonneg hh.1 hp.le,(div_le_one hp).mpr hh.2⟩
  rw [div_mul_cancel₀ _ hp.ne'] at e
  exact e (mem_iUnion.mpr ⟨⟨d,h⟩,by rw [mem_sphere,dist_eq_norm];exact hd⟩)

theorem leaves (hp : ‖x.2‖ = 1) (hs : x ∈ T.onO a)
    (hi : 0 ≤ ⟪x.2,x.1-T.ctr a.1 a.2⟫) (ht : 0 < t) : ¬touch a x t := by
  intro h
  unfold touch at h
  have e := line_sq (q:=x.1) (c:=T.ctr a.1 a.2) hp t
  change ‖x.1-T.ctr a.1 a.2‖ = T.radius a.1 at hs
  rw [hs,h] at e
  nlinarith

end Visibility
end Flows.Billiards3D.Section.Polygon
end
