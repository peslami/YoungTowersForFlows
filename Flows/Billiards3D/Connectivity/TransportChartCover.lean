import Flows.Billiards3D.Connectivity.TransportOpen
import Flows.Billiards3D.FluxCharts.ChartPrefix
import Flows.Billiards3D.ExceptionalVolume.Shape
/-! # Chart coverage on a fixed lifted sphere -/
open Set Billiard3D Real Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
local notation "X" => E3 × E3
variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T}
  {y : X} {i : ℤ} {j n : ℕ}
open ChartFlux Pencil Metric Curvature
local notation "Z" => Plane × Plane
variable {x : X} {m : Fin T.k} {d : Fin 3 → ℤ} {e h : ℝ} {F G : Frame}

/-- The chosen frame works simultaneously for all coordinate radii. -/
theorem cap_centered (F : Frame) (p : E3) (hp : ‖p‖ = 1) (e : cap F 0 = p)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ q in 𝓝 p, ‖q‖ = 1 → ∃ y ∈ ball (0 : Plane) δ, cap F y = q := by
  have he : F.v = p := by
    simpa [cap,Pencil.chart,direct,F.unit] using e
  have hs : ⟪F.v,p⟫ = 1 := by rw [he,real_inner_self_eq_norm_sq,hp,one_pow]
  have h₁ : ContinuousAt (fun q : E3 => ⟪F.v,q⟫) p :=
    continuousAt_const.inner continuousAt_id
  have hc : ContinuousAt (uncap F) p :=
    (h₁.inv₀ (by exact hs.trans_ne one_ne_zero)).smul F.project.continuous_of_finiteDimensional.continuousAt
  have hu : uncap F p = 0 :=
    cap_inj F ((cap_uncap F p hp (by rw [hs];exact one_pos)).trans e.symm)
  have hδ : ball (0 : Plane) δ ∈ 𝓝 (uncap F p) := by rw [hu]; exact ball_mem_nhds _ hd
  filter_upwards [hc.preimage_mem_nhds hδ,h₁.eventually
    (lt_mem_nhds (show 0 < ⟪F.v,p⟫ by rw [hs];exact one_pos))] with q hq ht
  exact fun hn => ⟨uncap F q,hq,cap_uncap F q hn ht⟩

theorem same_lift (hT : T.FiniteHorizon) (hx : x ∈ T.onO (m,d)) :
    ∀ᶠ u in 𝓝[T.MPos] x, u ∈ T.onO (m,d) := by
  have h : ContinuousAt (fun u : X => ‖u.1 - T.ctr m d‖) x :=
    (continuousAt_fst.sub continuousAt_const).norm
  have hi : ‖x.1 - T.ctr m d‖ < T.radius m + 4*offset T := by
    rw [show ‖x.1 - T.ctr m d‖ = T.radius m from hx]
    linarith [offset_pos hT]
  filter_upwards [h.continuousWithinAt.eventually (gt_mem_nhds hi),self_mem_nhdsWithin]
    with u hu hp
  obtain ⟨_,j,v,hj,_⟩ := hp
  have he : (j,v) = (m,d) := by
    by_contra hne
    exact hu.not_ge ((offset_separation hT).far hj hne)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact hj

theorem fixed_radius (hx : x ∈ T.onO (m,d)) :
    ‖(T.radius m)⁻¹ • (x.1-T.ctr m d)‖ = 1 := by
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (T.radius_pos m)).le,
    show ‖x.1-T.ctr m d‖ = T.radius m from hx,inv_mul_cancel₀ (T.radius_pos _).ne']

set_option maxHeartbeats 700000 in
theorem local_box (hT : T.FiniteHorizon) (hp : x ∈ T.MPos) (hx : x ∈ T.onO (m,d))
    (hF : cap F 0 = (T.radius m)⁻¹ • (x.1-T.ctr m d)) (hG : cap G 0 = x.2) (hh : 0 < h) :
    ∀ᶠ u in 𝓝[T.MPos] x, flow0 (offset T) u ∈ box T m F G (openCube 0 h) := by
  let f (u : X) := (T.radius m)⁻¹ • (u.1-T.ctr m d)
  have hc : ContinuousWithinAt f T.MPos x :=
    (show Continuous f by unfold f; fun_prop).continuousWithinAt
  have hv : ContinuousWithinAt Prod.snd T.MPos x := continuous_snd.continuousWithinAt
  filter_upwards [same_lift hT hx,self_mem_nhdsWithin,
    hc.eventually (cap_centered F _ (fixed_radius hx) hF _ (half_pos hh)),
    hv.eventually (cap_centered G _ hp.1 hG _ (half_pos hh))] with u hu hp' h₁ h₂
  obtain ⟨p,hu₁,he₁⟩ := h₁ (fixed_radius hu)
  obtain ⟨q,hu₂,he₂⟩ := h₂ hp'.1
  have hm : (p,q) ∈ openCube 0 h :=
    inscribed _ _ (mem_ball.mpr (max_lt (mem_ball.mp hu₁) (mem_ball.mp hu₂)))
  refine mem_iUnion.mpr ⟨d,_,⟨_,⟨(p,q),hm,rfl⟩,rfl⟩,?_⟩
  rw [← Table.flow0_tshift]
  change flow0 _ (tshift _ (coordAt (T:=T) (m,0) F G (p,q))) = _
  rw [tshift_coord]
  simp only [coordAt,pair,he₁,he₂,f,smul_inv_smul₀ (T.radius_pos m).ne',add_sub_cancel,
    Prod.mk.eta]

end Flows.Billiards3D.Section.Polygon.Passage
