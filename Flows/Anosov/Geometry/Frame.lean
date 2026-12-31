module

public import Flows.Anosov.Geometry.ChartModel
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Smooth frames adapted at their center -/

@[expose] public section
open Manifold Bundle Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Normal
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {u w : TangentSpace I₃ p} {b : Chart M}


/-- First coordinate vector.
Use this axis for the first chosen strong direction. -/
def first : Coordinates := ((1,0),0)
/-- Second coordinate vector.
Use this axis for the second strong direction. -/
def second : Coordinates := ((0,1),0)
/-- Vertical vector.
Place the generator on the last coordinate axis at the center. -/
def vertical : Coordinates := ((0,0),1)

/-- Regular coordinate chart.
Require three continuous derivatives for the chart and its inverse. -/
def Smooth (b : Chart M) : Prop :=
  ContMDiffOn I₃ Iᶜ 3 b b.source ∧ ContMDiffOn Iᶜ I₃ 3 b.symm b.target

/-- Coordinate differential.
Take the derivative in the manifold and coordinate models. -/
def coords (b : Chart M) (p : M) := mfderiv I₃ Iᶜ b p

/-- Prescribed differential.
Postcompose the manifold chart with the desired linear equivalence. -/
theorem prescribe [IsManifold I₃ 3 M] (p : M) (e : Space ≃L[ℝ] Coordinates) :
    ∃ b : Chart M, p ∈ b.source ∧ Smooth b ∧ ∀ v : TangentSpace I₃ p,
      coords b p v = e v := by
  let c := chartAt Space p
  let d := e.toHomeomorph.toOpenPartialHomeomorph
  have hp : p ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffOn I₃ I₃ 3 c c.source := contMDiffOn_chart
  have hc' : ContMDiffOn I₃ I₃ 3 c.symm c.target := contMDiffOn_chart_symm
  have hd : ContMDiff I₃ Iᶜ 3 d := e.contDiff.contMDiff
  have hd' : ContMDiff Iᶜ I₃ 3 d.symm := e.symm.contDiff.contMDiff
  refine ⟨c.trans d,⟨hp,Set.mem_univ _⟩,⟨?_,?_⟩,?_⟩
  · exact (hd.comp_contMDiffOn hc).mono inter_subset_left
  · exact hc'.comp hd'.contMDiffOn (fun z hz => hz.2)
  · intro v
    have h₁ := (hc.contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by decide)
    have h₂ := (hd (c p)).mdifferentiableAt (by decide)
    refine (mfderiv_comp_apply p h₂ h₁ v).trans ?_
    have h₃ : mfderiv I₃ I₃ c p v = v := by
      change mfderiv I₃ I₃ (extChartAt I₃ p) p v = _
      rw [mfderiv_extChartAt_self]
      rfl
    rw [h₃,mfderiv_eq_fderiv]
    exact DFunLike.congr_fun (e.hasFDerivAt.fderiv) v

/-- Axis spanning property.
A unit vector in a one-dimensional subspace spans it. -/
theorem axis_line {L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
    (hl : letI := A.smooth; LineField L) (hu : u ∈ L p) (hn : A.len p u = 1) :
    L p = Submodule.span ℝ {u} := by
  let := A.metric
  obtain ⟨U,v,_,hp,_,h⟩ := hl p
  have hd : Module.finrank ℝ (L p) = 1 := by
    rw [(h p hp).2,finrank_span_singleton (h p hp).1]
  exact eq_span_singleton_of_mem_of_finrank_eq_one hd hu (by
    rintro rfl
    simp [len] at hn)

/-- Frame at the center.
Straighten the two ordered strong axes and the generator at one point. -/
theorem frame (h : A.Axes p u w ∨ A.Axes p w u) :
    ∃ b : Chart M, p ∈ b.source ∧ Smooth b ∧
      coords b p u = first ∧ coords b p w = second ∧ coords b p (A.X p) = vertical := by
  let := A.smooth
  let L : Coordinates →ₗ[ℝ] TangentSpace I₃ p :=
    { toFun := fun c => c.1.1 • u + c.1.2 • w + c.2 • A.X p
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
      map_smul' := by intros; simp [smul_add,smul_smul] }
  have hs : Submodule.span ℝ {u} ⊔ Submodule.span ℝ {w} = A.stable p ⊔ A.unstable p := by
    rcases h with h|h
    · rw [axis_line A.unstable_line h.1 h.2.1,axis_line A.stable_line h.2.2.1 h.2.2.2,sup_comm]
    · rw [axis_line A.unstable_line h.1 h.2.1,axis_line A.stable_line h.2.2.1 h.2.2.2]
  have hf : Function.Surjective L := by
    intro z
    have hz : z ∈ Submodule.span ℝ {u} ⊔ Submodule.span ℝ {w} ⊔ Submodule.span ℝ {A.X p} := by
      rw [hs,sup_right_comm,A.splitting]
      exact Submodule.mem_top
    obtain ⟨d,hd,e,he,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hd
    obtain ⟨i,rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨j,rfl⟩ := Submodule.mem_span_singleton.mp hb
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp he
    exact ⟨((i,j),k),rfl⟩
  have hdim : Module.finrank ℝ Coordinates = Module.finrank ℝ (TangentSpace I₃ p) := by
    change Module.finrank ℝ Coordinates = Module.finrank ℝ Space
    simp [Space,Coordinates,Module.finrank_prod]
  have hi : Function.Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hf
  let E : Coordinates ≃ₗ[ℝ] Space := LinearEquiv.ofBijective L ⟨hi,hf⟩
  let e := E.toContinuousLinearEquiv
  obtain ⟨b,hp,hb,hc⟩ := prescribe p e.symm
  refine ⟨b,hp,hb,?_,?_,?_⟩
  · refine (hc (u)).trans (e.symm_apply_eq.mpr ?_)
    change u = L first
    simp [L,first]
  · refine (hc (w)).trans (e.symm_apply_eq.mpr ?_)
    change w = L second
    simp [L,second]
  · refine (hc (A.X p)).trans (e.symm_apply_eq.mpr ?_)
    change A.X p = L vertical
    simp [L,vertical]

/-- Projection along a vector.
Remove the third coordinate along a transverse vector. -/
def cut (X : Coordinates) : Coordinates →ₗ[ℝ] ℝ × ℝ where
  toFun v := v.1 - (v.2 / X.2) • X.1
  map_add' a b := by simp [add_div,add_smul]; abel
  map_smul' t a := by simp [smul_sub,smul_smul,mul_div_assoc]

/-- Transverse differential.
Project chart coordinates along the generator. -/
def plane (A : Flow M) (b : Chart M) (p : M) : TangentSpace I₃ p →ₗ[ℝ] ℝ × ℝ :=
  (cut (coords b p (A.X p))).comp (coords b p).toLinearMap

/-- Projection formula.
Write the transverse component in coordinates. -/
theorem plane_apply (v : TangentSpace I₃ p) :
    plane A b p v = (coords b p v).1 -
      ((coords b p v).2 / (coords b p (A.X p)).2) • (coords b p (A.X p)).1 := rfl

/-- Projection of the generator.
The generator projects to zero at transverse points. -/
theorem plane_X (h : (coords b p (A.X p)).2 ≠ 0) : plane A b p (A.X p) = 0 := by
  rw [plane_apply,div_self h,one_smul,sub_self]

/-- Projection of a quotient line.
The arbitrary flow component disappears under projection. -/
theorem plane_slope {v : TangentSpace I₃ p} {r : ℝ} (hv : A.Slope p u w r v) (h : (coords b p (A.X p)).2 ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ plane A b p v = c • (plane A b p u + r • plane A b p w) := by
  obtain ⟨c,d,hc,rfl⟩ := hv
  exact ⟨c,hc,by rw [map_add,map_smul,map_smul,map_add,map_smul,plane_X h,smul_zero,add_zero]⟩

end Flows.Anosov.Flow.Normal
