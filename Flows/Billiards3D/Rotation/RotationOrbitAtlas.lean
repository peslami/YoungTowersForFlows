import Flows.Billiards3D.Rotation.RotationOrbitAtlasLeaf
import Flows.Billiards3D.Rotation.RotationOrbitDescendantNull
import Flows.Billiards3D.Fronts.FrontFacts

/-! # Uniform charts at every positive depth on incoming disks -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Angular.Jacobian Guard
variable {T : Table} {P : Params} {D : Disk} {ℓ m : StdPair}
    {O : E3 ≃ₗᵢ[ℝ] E3} {A B J K L M C t l d h H : ℝ} {k : ℕ}
    {ψ : E2 → E2} {c : E2 → ℝ}

/-- Enlarging the inverse coefficient.
The prescribed count, duration and inverse function stay fixed. -/
theorem move_abs (H : Move T P ℓ m k t (J*P.νs P.a^k)) :
    Move T P ℓ m k t (|J| *P.νs P.a^k) := by
  obtain ⟨hd,Y,hY⟩ := H
  refine ⟨hd,Y,fun u hu => ?_⟩
  obtain ⟨hu',he,hf,hc⟩ := hY u hu
  exact ⟨hu',he,hf,fun v hv => (hc v hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_abs_self _) (pow_nonneg (P.νs_pos P.a_pos).le k)) (norm_nonneg _))⟩

set_option maxHeartbeats 1200000 in
/-- Uniform atlas of the tilted disks.
Choose the constants before the disk, tilt and number of collisions.
For each tilt and positive depth the charts transfer full area even
after a separate exceptional set has been removed in each chart. -/
theorem disk_atlas (ha : T.Adm P) (hr : room P h) (hl : 0 ≤ L) (hG : Growth T P A B J) :
    ∃ R ε K M C : ℝ, 1 < R ∧ 0 < ε ∧ 0 ≤ K ∧ 0 ≤ M ∧ 0 ≤ C ∧
      ∀ D : Disk, D.T = T → D.P = P → 0 < D.δ → D.δ ≤ ε → ‖D.a‖ ≤ D.δ →
        ∀ (i : Fin T.k) (w : Fin 3 → ℤ),
          Incoming T P h L D.F D.τ D.g D.z (R*D.δ) i w → D.Atlas K M C := by
  obtain ⟨R,η,K₀,B₀,hR,hη,_,_,H⟩ := rotated_with_surface ha hr hl
  obtain ⟨K,hK,hK₀,hk⟩ := invariant_bound T P K₀
  obtain ⟨V,hV,hb⟩ := derivative_bounds P.sf_pos.le hl
  have hE : 0 < expansion P (2*h+1) := by
    have := P.b_pos
    have := hr.1
    unfold expansion
    positivity
  obtain ⟨C,hC,hc⟩ := plane_descendants (K := K) ha hV hE
  have hp := P.sf_pos
  let ε := min η (min (1/4) (P.sf/2))
  refine ⟨R,ε,K,2*|J|/expansion P (2*h+1),C,hR,by unfold ε; positivity,hK.le,
    by positivity,hC.le,?_⟩
  rintro D rfl rfl hd hd' ha' i w hi l hl' n hn Q hQ
  let b := l • D.a
  let q := front D.F D.τ D.g D.z b
  let p := velocity D.F D.g b
  let d := R*D.δ
  have hdη := hd'.trans (min_le_left _ _)
  have hbd : ‖b‖ ≤ D.δ := by
    rw [show b = l • D.a from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hl'.1]
    exact (mul_le_of_le_one_left (norm_nonneg D.a) hl'.2.le).trans ha'
  have hbd' := hbd.trans hd'
  have hδ : D.δ < d := lt_mul_of_one_lt_left hd hR
  obtain ⟨hsize,hs,⟨O,ho,hinit,hready,hL,_,_,_⟩,hgeo⟩ :=
    H D.F D.τ D.g D.z b D.δ i w hd hdη (hbd.trans hdη) hi
  have ht (y) (hy : y ∈ ball D.z d) : |time D.τ D.z b y| ≤ D.P.sf :=
    hi.time_le hr hsize (hbd'.trans ((min_le_right _ _).trans (min_le_right _ _))) hy
  have hclear (y) (hy : y ∈ ball D.z D.δ) :
      Clear D.T D.P (q y,p y) ∧ |time D.τ D.z b y| ≤ D.P.sf :=
    ⟨clear_of_margin hη (hgeo y hy).1,ht _ (ball_subset_ball hδ.le hy)⟩
  obtain ⟨hq,hq'⟩ := hb D.F D.τ D.g D.z b d hi.regular
    (hbd'.trans ((min_le_right _ _).trans (min_le_left _ _))) ht
  let l₀ := patch O q D.z d D.δ
  have hstart : Starts D.T D.P l₀ := Or.inl ⟨hinit,hready⟩
  have hcurv : Lip K l₀ := fun x hx y hy =>
    (hL x hx y hy).trans (mul_le_mul_of_nonneg_right hK₀ (norm_nonneg _))
  obtain ⟨G,σ,hg,hm,hsp,hmv,_⟩ := hG.regular ha hK.le hk l₀ hstart hcurv n hn
  have h0 := hstart.pre
  choose ψ c A' hψ hw using fun j =>
    hc hs ho hδ hq hq' h0 hcurv (hmv j).2.descent (hm j).1.std.isGen
  let f := fun j => backCoord O q D.z d ∘ ψ j
  have hu (j) : D.Leaf l n K (2*|J|/expansion D.P (2*h+1)) C (G.pair j) (f j) :=
    leaf_of_move ha hn hs ho hδ h0 (hm j).1 (hm j).2 (hψ j)
      (move_abs (hmv j).2) (abs_nonneg J) hclear hV hq hq' (hw j)
  have hx := plane_cover_ae (Q := fun j => Q (G.pair j) (f j)) ha hs ho hd hδ h0 hg hsp
    (fun j => (hmv j).1.1) hψ (fun j => hQ _ _ (hu j))
  filter_upwards [hx] with y hy
  obtain ⟨j,v,hv,he,hh⟩ := hy
  exact ⟨G.pair j,f j,hu j,v,hv,he,hh⟩

end Flows.Billiards3D.Front.Rotation.Transport
