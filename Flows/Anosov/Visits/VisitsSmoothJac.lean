module

public import Flows.Anosov.Visits.VisitsSpatialRate

/-! # The Jacobian in a smooth chart -/

@[expose] public section
open Set Filter Manifold Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Flow.Normal Passage Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {V : Volume M} {x : Coordinates}

/-- Positivity of the chart density.
Evaluate the reference volume on the coordinate frame. -/
theorem smooth_density_pos (h : Reference A V) (hb : Smooth b) (hx : x ∈ b.target) :
    0 < chartDensity V b x := by
  apply abs_pos.mpr
  apply h.nonzero
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  let L := coords b (b.symm x)
  have he (i : Fin 3) : L (frame b x i) = ![(0,1),((1,0),0),((0,1),0)] i := hb.right hx _
  have hh := congrArg L hg
  rw [map_sum,map_zero] at hh
  simp only [map_smul,he,Fin.sum_univ_three] at hh
  change g 0 • ((0,1):Coordinates) + g 1 • (((1,0),0):Coordinates) +
    g 2 • (((0,1),0):Coordinates) = (0:Coordinates) at hh
  fin_cases i
  · simpa using congrArg Prod.snd hh
  · simpa using congrArg (fun u : Coordinates => u.1.1) hh
  · simpa using congrArg (fun u : Coordinates => u.1.2) hh

/-- Volume change along a local trajectory.
Read both spatial determinants in a common smooth chart. -/
theorem smooth_jac (h : Reference A V) (hb : Smooth b) (hx : x ∈ b.target)
    {t : ℝ} (ht : A.act t (b.symm x) ∈ b.source) :
    h.jac t (b.symm x) * chartDensity V b x =
      |(fderiv ℝ (fun y => trajectory A b y t) x).det| *
        chartDensity V b (trajectory A b x t) := by
  let p := b.symm x
  let q := A.act t p
  let v : Fin 3 → Coordinates := ![(0,1),((1,0),0),((0,1),0)]
  let L := (fderiv ℝ (fun y => trajectory A b y t) x).toLinearMap
  let D : Coordinates →ₗ[ℝ] TangentSpace I₃ q := (mfderiv Iᶜ I₃ b.symm (b q)).toLinearMap
  let G := (V q).compLinearMap D
  have hd : chartDensity V b (trajectory A b x t) = |G v| := by
    change |V (b.symm (b q)) (frame b (b q))| = _
    rw [b.left_inv ht]
    rfl
  have hh : (fun i => mfderiv I₃ I₃ (A.act t) p (frame b x i)) = D ∘ L ∘ v := by
    funext i
    have h₁ := (hb.2.contMDiffAt (b.open_target.mem_nhds hx)).mdifferentiableAt (by decide)
    have h₂ := (A.spatial t (b.symm x)).mdifferentiableAt (by decide)
    have h₃ := (hb.1.contMDiffAt (b.open_source.mem_nhds ht)).mdifferentiableAt (by decide)
    have h' := mfderiv_comp_apply x h₃ (h₂.comp x h₁) (v i)
    erw [mfderiv_eq_fderiv,mfderiv_comp_apply x h₂ h₁] at h'
    exact (hb.left ht _).symm.trans (congrArg D h'.symm)
  have he := (h.jac_spec t p (frame b x)).symm
  rw [hh] at he
  refine he.trans ?_
  change |G (L ∘ v)| = _
  rw [Relative.triple,abs_mul,hd]

end Flows.Anosov.Visits
