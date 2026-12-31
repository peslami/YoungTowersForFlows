import Flows.Billiards3D.ExceptionalVolume.ChartSlice

/-! # Cubes with arbitrary measurable choices of faces, and local chart coverage -/
open Billiard3D MeasureTheory Filter Set Metric
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
open ChartFlux Curvature
local notation "Z" => Plane × Plane

def openCube (z : Z) (h : ℝ) : Set (Z) :=
  {x | ∀ i : Fin 2, |(x.1-z.1) i| < h/2 ∧ |(x.2-z.2) i| < h/2}

def closedCube (z : Z) (h : ℝ) : Set (Z) :=
  {x | ∀ i : Fin 2, |(x.1-z.1) i| ≤ h/2 ∧ |(x.2-z.2) i| ≤ h/2}

theorem openCube_meas (z : Z) (h : ℝ) : MeasurableSet (openCube z h) := by
  simp only [openCube,ofPred_forall,ofPred_and]
  refine MeasurableSet.iInter fun i => ?_
  have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous
  exact (measurableSet_lt (h₁.comp (continuous_fst.sub continuous_const)).abs.measurable
    measurable_const).inter
    (measurableSet_lt (h₁.comp (continuous_snd.sub continuous_const)).abs.measurable measurable_const)

theorem closedCube_meas (z : Z) (h : ℝ) : MeasurableSet (closedCube z h) := by
  simp only [closedCube,ofPred_forall,ofPred_and]
  refine MeasurableSet.iInter fun i => ?_
  have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous
  exact (measurableSet_le (h₁.comp (continuous_fst.sub continuous_const)).abs.measurable
    measurable_const).inter
    (measurableSet_le (h₁.comp (continuous_snd.sub continuous_const)).abs.measurable measurable_const)

variable {h : ℝ} {z : Z} {W : Set (Z)}

theorem open_sub_closed (z : Z) (h : ℝ) : openCube z h ⊆ closedCube z h :=
  fun _ hx i => ⟨(hx i).1.le,(hx i).2.le⟩

theorem inscribed (z : Z) (h : ℝ) : ball z (h/2) ⊆ openCube z h := by
  intro x hx i
  rw [mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff] at hx
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact ⟨(PiLp.norm_apply_le _ i).trans_lt hx.1,(PiLp.norm_apply_le _ i).trans_lt hx.2⟩

theorem circumscribed (z : Z) (hh : 0 < h) : closedCube z h ⊆ ball z h := by
  have plane (y : Plane) (hy : ∀ i, |y i| ≤ h/2) : ‖y‖ < h := by
    have he := EuclideanSpace.norm_sq_eq y
    rw [Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs] at he
    have hs (i) := (sq_le_sq₀ (abs_nonneg _) (half_pos hh).le).mpr (hy i)
    nlinarith [hs 0,hs 1]
  intro x hx
  rw [mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff]
  exact ⟨plane _ (fun i => (hx i).1),plane _ (fun i => (hx i).2)⟩

def cubeCoeff : ℝ := ballCoeff / 16

theorem cubeCoeff_pos : 0 < cubeCoeff := div_pos ballCoeff_pos (by norm_num)

/-- The bounds permit arbitrary measurable face conventions. -/
theorem cube_bounds (hh : 0 < h) (_hm : MeasurableSet W)
    (hl : openCube z h ⊆ W) (hu : W ⊆ closedCube z h) :
    cubeCoeff*h^4 ≤ chartVolume.real W ∧ ∀ y ∈ W, W ⊆ ball y (4*h) := by
  have hsub := hu.trans (circumscribed _ hh)
  constructor
  · have hf : chartVolume W ≠ ⊤ := ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
    apply le_trans _ (measureReal_mono ((inscribed _ _).trans hl) hf)
    rw [ball_volume _ (half_pos hh).le,cubeCoeff]
    exact le_of_eq (by ring)
  intro y hy x hx
  rw [mem_ball]
  refine (dist_triangle x z y).trans_lt ?_
  rw [dist_comm z y]
  linarith [mem_ball.mp (hsub hx),mem_ball.mp (hsub hy)]

def uncap (F : Frame) (q : E3) := ⟪F.v,q⟫⁻¹ • F.project q

theorem cap_uncap (F : Frame) (q : E3) (hq : ‖q‖ = 1) (hp : 0 < ⟪F.v,q⟫) :
    cap F (uncap F q) = q := by
  have he : F.v + F.lift (uncap F q) = ⟪F.v,q⟫⁻¹ • q := by
    rw [uncap,map_smul,Frame.lift_project,transverse,smul_sub,inv_smul_smul₀ hp.ne']
    abel
  rw [cap,chart,he,direct,norm_smul,hq,mul_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_smul_smul₀ (inv_pos.mpr hp).ne']

theorem cap_around (p : E3) (hp : ‖p‖ = 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ F : Frame, cap F 0 = p ∧
      ∀ᶠ q in 𝓝 p, ‖q‖ = 1 → ∃ y ∈ ball (0 : Plane) δ, cap F y = q := by
  let F := Frame.make p hp
  have he : F.v = p := rfl
  have hs : ⟪F.v,p⟫ = 1 := by rw [he,real_inner_self_eq_norm_sq,hp,one_pow]
  have h₁ : ContinuousAt (fun q : E3 => ⟪F.v,q⟫) p :=
    continuousAt_const.inner continuousAt_id
  have hc : ContinuousAt (uncap F) p :=
    (h₁.inv₀ (by exact hs.trans_ne one_ne_zero)).smul F.project.continuous_of_finiteDimensional.continuousAt
  have hu : uncap F p = 0 := by
    have h : ‖F.project p‖ = 0 := by
      rw [Frame.project_norm,transverse,hs,one_smul,he,sub_self,norm_zero]
    rw [uncap,norm_eq_zero.mp h,smul_zero]
  refine ⟨F,by rw [← hu,cap_uncap F p hp (by rw [hs]; exact one_pos)],?_⟩
  have hδ : ball (0 : Plane) δ ∈ 𝓝 (uncap F p) := by rw [hu]; exact ball_mem_nhds _ hd
  filter_upwards [hc.preimage_mem_nhds hδ,h₁.eventually
    (lt_mem_nhds (show 0 < ⟪F.v,p⟫ by rw [hs];exact one_pos))] with q hq ht
  exact fun hn => ⟨uncap F q,hq,cap_uncap F q hn ht⟩

end Flows.Billiards3D.Section.Polygon.Pencil
end
