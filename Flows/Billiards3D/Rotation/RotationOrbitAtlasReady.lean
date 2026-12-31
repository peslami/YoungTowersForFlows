import Flows.Billiards3D.Rotation.RotationOrbitAtlas
import Flows.Billiards3D.Rotation.RotationOrbitSupport
import Flows.Billiards3D.Transport.TransportBase

/-! # A common set of bounds for all tilts on the incoming disks -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Angular.Jacobian Guard
variable {T : Table} {P : Params} {D : Disk} {ℓ m : StdPair}
    {O : E3 ≃ₗᵢ[ℝ] E3} {A B J K L M C t l d h H : ℝ} {k : ℕ}
    {ψ : E2 → E2} {c : E2 → ℝ}

/-- Restriction of an incoming disk.
Use the same contact label and plane coordinates on a smaller disk. -/
theorem incoming_restrict {F : Plane} {τ : E2 → ℝ} {g : E2 → E2} {z : E2}
    {i : Fin T.k} {w : Fin 3 → ℤ} {r : ℝ}
    (a : Incoming T P h L F τ g z d i w) (hr : r ≤ d) :
    Incoming T P h L F τ g z r i w := by
  have hs : ball z r ⊆ ball z d := ball_subset_ball hr
  have hreg := a.regular
  refine ⟨⟨convex_ball _ _,fun _ hx => hreg.smooth _ (hs hx),
    fun _ hx => hreg.grad _ (hs hx),fun _ hx => hreg.small _ (hs hx),
    fun _ hx => hreg.bound _ (hs hx),fun _ hx _ hy => hreg.lip _ (hs hx) _ (hs hy)⟩,
    fun _ hx => a.early _ (hs hx),?_,fun _ hx => a.contact _ (hs hx)⟩
  exact ⟨fun _ hx _ hy => a.cone.1 _ (image_mono hs hx) _ (image_mono hs hy),
    fun _ hx _ hy => a.cone.2 _ (image_mono hs hx) _ (image_mono hs hy)⟩

set_option maxHeartbeats 800000 in
/-- Uniform bounds on incoming disks.
The initial curvature estimate uses the centered chart on the actual
domain. The disk and the geometric decay factor are chosen after the
bounds on the initial plane and all later sections. -/
theorem ready_disks (ha : T.Adm P) (hr : room P h) (hl : 0 ≤ L) (hG : Growth T P A B J) :
    ∃ (R ε : ℝ) (U : Disk.Bounds), 1 < R ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ (F : Plane) (τ : E2 → ℝ) (g : E2 → E2) (z a : E2) (δ e : ℝ)
        (i : Fin T.k) (w : Fin 3 → ℤ), δ ∈ Ioc (0:ℝ) ε → e ∈ Ioc (0:ℝ) δ →
        Incoming T P h L F τ g z (R*δ) i w →
        (∃ ℓ, Centered P ℓ F h ∧ ball z (R*δ) ⊆ domain F ℓ ∧
          τ = delay F ℓ h ∧ g = grad F ℓ) →
        ∀ m : E2 → ℝ, ‖a‖ ≤ e → ∀ θ ∈ Ioo (0:ℝ) 1,
          Disk.Ready ⟨T,P,F,τ,g,z,a,δ,e,θ,m⟩ U := by
  obtain ⟨R,r,K,M,C,hR,hr',hK,hM,hC,hA⟩ := disk_atlas ha hr hl hG
  obtain ⟨S,s,_,hs,hS⟩ := uniform_orbit_margin ha hr hl
  obtain ⟨N,_,hN⟩ := Transverse.plane_bounds P.sf L
  let V := max P.sf⁻¹ N
  let U : Disk.Bounds :=
    ⟨T,P,angularBounds P hr.1.le V,K,M,C,L,ha,rfl,rfl,min_le_left _ _,
      (show P.sf⁻¹ ≤ V from le_max_left _ _).trans
        ((le_max_left _ _).trans (le_max_right _ _)),hK,hM,hC,hl⟩
  let ε := min (min r s) (min (1/4) (min (P.κ^2) ((P.κ⁻¹)^2)))
  have hκ := P.κ_pos
  have hε : ε ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hR' := hR.trans_le (le_max_left R S)
  refine ⟨max R S,ε,U,hR',by unfold ε; positivity,by linarith,?_⟩
  rintro F τ g z a δ e i w hd he hi ⟨ℓ,hf,hsub,_,hgrad⟩ m hb θ hθ
  let D : Disk := ⟨T,P,F,τ,g,z,a,δ,e,θ,m⟩
  have ht := hd.2.trans hε
  have hδ := le_mul_of_one_le_left hd.1.le hR'.le
  have hreg := (incoming_restrict hi hδ).regular
  have hsplit : δ ≤ min (min r s) (min (1/4) (min (P.κ^2) ((P.κ⁻¹)^2))) := hd.2
  simp only [le_min_iff] at hsplit
  obtain ⟨⟨hd₁,hd₂⟩,_,h₁,h₂⟩ := hsplit
  have hwidth : width δ e θ 0 ≤ δ := by
    rw [width,pow_zero,mul_one]
    exact Real.sqrt_le_iff.mpr ⟨hd.1.le,by nlinarith [he.2,hd.1]⟩
  have hmargin := hS F τ g z δ e i w ⟨hd.1,hd₂⟩ he.2
    (incoming_restrict hi (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.1.le))
  have hatlas := hA D rfl rfl hd.1 hd₁ (hb.trans he.2) i w
    (incoming_restrict hi (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.1.le))
  refine ⟨rfl,rfl,⟨hd.1,ht⟩,he,hb,hθ,hwidth.trans (le_min (by linarith) h₁),
    hwidth.trans h₂,⟨s,hs,hmargin⟩,hreg,hatlas,?_⟩
  intro p hu hp
  have hangle : ‖p.2 • a‖ ≤ e := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp.2.le).trans hb
  have hsmall := (hangle.trans he.2).trans ht
  have hbound := hN F hreg hsmall (fun y hy => (hmargin y hy _ hangle).2.1)
  exact Disk.initial_cone (D := D) hr.1.le hf hreg hgrad hu
    (hsub (ball_subset_ball hδ hu)) hsmall ((hbound p.1 hu).1.trans (le_max_right _ _))

end Flows.Billiards3D.Front.Rotation.Transport
