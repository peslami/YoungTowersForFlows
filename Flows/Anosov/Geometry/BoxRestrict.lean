module

public import Flows.Anosov.Geometry.BoxOrbit

/-! # Restriction of local coordinates to a product box -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Labels
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
  {p : M} {f : M → Coordinates} {b : Chart M}

/-- Derivative conditions.
The two labels have zero derivative in the stable and unstable directions respectively. -/
def Along (A : Flow M) (f : M → Coordinates) (p : M) : Prop :=
  Speed A f p ∧
    (∀ v ∈ A.stable p, (mfderiv I₃ Iᶜ f p v).1.1 = 0) ∧
    (∀ v ∈ A.unstable p, (mfderiv I₃ Iᶜ f p v).1.2 = 0)

/-- Local equality of coordinates.
All three derivative conditions are unchanged by equality near a point. -/
theorem Along.congr {g : M → Coordinates} (ha : Along A f p) (he : g =ᶠ[𝓝 p] f) :
    Along A g p := by
  unfold Along Speed
  rw [he.mfderiv_eq]
  exact ⟨⟨ha.1.1.congr_of_eventuallyEq he,ha.1.2⟩,ha.2⟩

/-- Coordinate cube.
Take equal open intervals centered at the origin in all three coordinates. -/
def cube (r : ℝ) := (Ioo (-r) r ×ˢ Ioo (-r) r) ×ˢ Ioo (-r) r

/-- Open cube.
The three intervals are open. -/
theorem cube_open (r : ℝ) : IsOpen (cube r) :=
  (isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo

/-- Center of the cube.
A positive radius includes the origin. -/
theorem cube_mem {r : ℝ} (hr : 0 < r) : 0 ∈ cube r :=
  let h : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos hr,hr⟩
  ⟨⟨h,h⟩,h⟩

/-- Cube inside a neighborhood.
Choose one radius for all coordinates. -/
theorem cube_nhds {P : Coordinates → Prop} (h : ∀ᶠ z in 𝓝 0, P z) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ cube r, P z := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r,hr,fun z hz => hs ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
  simp only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero]
  exact max_lt (max_lt (abs_lt.mpr hz.1.1) (abs_lt.mpr hz.1.2)) (abs_lt.mpr hz.2)

/-- Control on a smaller cube.
Keep the inverse images and orbit segments within the region of the derivative estimates. -/
theorem shrink (hp : p ∈ b.source) (hz : b p = 0)
    (ht : ∀ᶠ z in 𝓝 (0:Coordinates), ContMDiffAt Iᶜ I₃ 1 b.symm z)
    (ha : ∀ᶠ x in 𝓝 p, Along A b x) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ cube r,
      z ∈ b.target ∧ ContMDiffAt Iᶜ I₃ 1 b.symm z ∧ Along A b (b.symm z) ∧
      A.act z.2 (disk b z.1) ∈ b.source ∧ Speed A b (A.act z.2 (disk b z.1)) := by
  have h₀ : (0:Coordinates) ∈ b.target := hz ▸ b.map_source hp
  have h₁ : b.symm 0 = p := by rw [← hz,b.left_inv hp]
  have hc : ContinuousAt b.symm 0 := b.symm.continuousAt h₀
  have hb : ContinuousAt (fun z : Coordinates => disk b z.1) 0 :=
    hc.comp (f := fun z : Coordinates => (z.1,(0:ℝ))) (continuous_fst.prodMk continuous_const).continuousAt
  have hd : ContinuousAt (fun z : Coordinates => A.act z.2 (disk b z.1)) 0 :=
    A.joint.continuousAt.comp (continuous_snd.continuousAt.prodMk hb)
  have hd' : Tendsto (fun z : Coordinates => A.act z.2 (disk b z.1)) (𝓝 0) (𝓝 p) := by
    have he : A.act (0:Coordinates).2 (disk b (0:Coordinates).1) = p := (A.zero _).trans h₁
    exact he ▸ hd.tendsto
  have hc' : Tendsto b.symm (𝓝 0) (𝓝 p) := h₁ ▸ hc.tendsto
  apply cube_nhds
  filter_upwards [b.open_target.mem_nhds h₀,ht,hc'.eventually ha,
    hd' (b.open_source.mem_nhds hp),hd'.eventually ha] with z h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅.1⟩

/-- Restriction preserving coordinates.
Restrict to the cube where the new time coordinate equals elapsed time along each orbit. -/
theorem restrict_exact (hp : p ∈ b.source) (hz : b p = 0)
    (ht : ∀ᶠ z in 𝓝 (0:Coordinates), ContMDiffAt Iᶜ I₃ 1 b.symm z)
    (ha : ∀ᶠ x in 𝓝 p, Along A b x) :
    ∃ d : Chart M, A.Adapted d ∧ p ∈ d.source ∧ d p = 0 ∧ d =ᶠ[𝓝 p] b := by
  obtain ⟨r,hr,hs⟩ := shrink hp hz ht ha
  let d := (b.symm.restrOpen (cube r) (cube_open r)).symm
  have he : d.target = cube r :=
    inter_eq_right.mpr (show cube r ⊆ b.target from fun z h => (hs z h).1)
  have hf (x : M) (hx : x ∈ d.source) : Along A d x := by
    have hdx : d x ∈ cube r := he ▸ d.map_source hx
    have h : Along A d (d.symm (d x)) := (hs _ hdx).2.2.1
    rwa [d.left_inv hx] at h
  refine ⟨d,⟨⟨r,r,r,hr,hr,hr,he⟩,fun x hx => (hf x hx).1.1.contMDiffWithinAt,
    ?_,?_,fun x hx => (hf x hx).2⟩,?_,hz,EventuallyEq.rfl⟩
  · intro z h
    rw [he] at h
    exact (hs z h).2.1.contMDiffWithinAt
  · intro u t h
    rw [he] at h
    have h₀ : (u,(0:ℝ)) ∈ cube r := ⟨h.1,neg_neg_of_pos hr,hr⟩
    have hv := orbit (p := disk b u) hr
      (fun s h' => (hs (u,s) ⟨h.1,h'⟩).2.2.2.2) t h.2
    rw [disk,b.right_inv (hs _ h₀).1,add_zero] at hv
    change b.symm (u,t) = A.act t (b.symm (u,0))
    exact (congrArg b.symm hv.symm).trans (b.left_inv (hs (u,t) h).2.2.2.1)
  · exact ⟨hp,show b p ∈ cube r from hz.symm ▸ cube_mem hr⟩

/-- Existence of the restriction.
Keep the adapted box and its center. -/
theorem restrict (hp : p ∈ b.source) (hz : b p = 0)
    (ht : ∀ᶠ z in 𝓝 (0:Coordinates), ContMDiffAt Iᶜ I₃ 1 b.symm z)
    (ha : ∀ᶠ x in 𝓝 p, Along A b x) :
    ∃ d : Chart M, A.Adapted d ∧ p ∈ d.source ∧ d p = 0 := by
  obtain ⟨d,hd,hp',hz',_⟩ := restrict_exact hp hz ht ha
  exact ⟨d,hd,hp',hz'⟩

end Flows.Anosov.Flow.Labels
