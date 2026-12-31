module

public import Flows.Anosov.Geometry.Coordinate

/-! # Projective action in smooth charts -/

@[expose] public section
open Manifold Bundle Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Normal
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {u w v : TangentSpace I₃ p} {b d : Chart M} {s t r a c : ℝ}

/-- Left inverse differential.
Differentiate the local identity on the source. -/
theorem Smooth.left (hb : Smooth b) (hp : p ∈ b.source) (v : TangentSpace I₃ p) :
    mfderiv Iᶜ I₃ b.symm (b p) (coords b p v) = v := by
  have h₁ := (hb.1.contMDiffAt (b.open_source.mem_nhds hp)).mdifferentiableAt (by decide)
  have h₂ := (hb.2.contMDiffAt (b.open_target.mem_nhds (b.map_source hp))).mdifferentiableAt (by decide)
  refine (mfderiv_comp_apply p h₂ h₁ v).symm.trans ?_
  have he : b.symm ∘ b =ᶠ[𝓝 p] id :=
    eventuallyEq_of_mem (b.open_source.mem_nhds hp) (fun _ hx => b.left_inv hx)
  rw [he.mfderiv_eq,mfderiv_id]
  rfl

/-- Representative of a quotient line.
Lift the normalized horizontal vector using the inverse chart. -/
def representative (b : Chart M) (p : M) (s : ℝ) : TangentSpace I₃ p :=
  mfderiv Iᶜ I₃ b.symm (b p) ((1,s),0)

/-- Transverse decomposition.
Separate the generator component in chart coordinates. -/
theorem decompose {v : TangentSpace I₃ p} (hX : (coords b p (A.X p)).2 ≠ 0) :
    (coords b p v : Coordinates) = (plane A b p v,(0:ℝ)) +
      ((coords b p v).2 / (coords b p (A.X p)).2) • (show Coordinates from coords b p (A.X p)) := by
  apply Prod.ext
  · exact (sub_add_cancel _ _).symm
  · change (coords b p v).2 = 0 + ((coords b p v).2 / (coords b p (A.X p)).2) *
      (coords b p (A.X p)).2
    rw [zero_add,div_mul_cancel₀ _ hX]

/-- Normalization of a projected vector.
Extract the first component as the scale factor. -/
theorem ratio_vector (P Q : ℝ × ℝ) (h : P.1 + r*Q.1 ≠ 0) :
    (P + r • Q,(0:ℝ)) = (P.1 + r*Q.1) • ((1,ratio P Q r),(0:ℝ)) := by
  ext <;> simp [ratio,mul_div_cancel₀ _ h]

/-- Slope of the representative.
Lift the transverse decomposition back to the tangent space. -/
theorem Smooth.slope (hb : Smooth b) (hp : p ∈ b.source)
    (hX : (coords b p (A.X p)).2 ≠ 0)
    (h : Close (plane A b p u) (plane A b p w)) (hr : |r| ≤ 1) :
    A.Slope p u w r (representative b p (ratio (plane A b p u) (plane A b p w) r)) := by
  let P := plane A b p u
  let Q := plane A b p w
  let k := P.1 + r*Q.1
  have hn : k ≠ 0 := abs_pos.mp (lt_trans (by norm_num) (h.den hr).1)
  let l := (coords b p (u+r • w)).2 / (coords b p (A.X p)).2
  have he := decompose (v := u+r • w) hX
  rw [map_add (plane A b p),map_smul (plane A b p),ratio_vector P Q hn] at he
  let B : Coordinates →ₗ[ℝ] TangentSpace I₃ p :=
    (mfderiv Iᶜ I₃ b.symm (b p)).toLinearMap
  let Y : Coordinates := coords b p (A.X p)
  let z := representative b p (ratio P Q r)
  have hY : B Y = A.X p := hb.left hp _
  have hm : u+r • w = B (k • ((1,ratio P Q r),0) + l • Y) :=
    (hb.left hp _).symm.trans (congrArg B he)
  rw [map_add B,map_smul B,map_smul B,hY] at hm
  change u+r • w = k • z + l • A.X p at hm
  refine ⟨k⁻¹,-(k⁻¹*l),inv_ne_zero hn,?_⟩
  rw [hm,smul_add,inv_smul_smul₀ hn,smul_smul,neg_smul,add_assoc,add_neg_cancel,add_zero]

/-- Slope in a chart.
Read the ratio of the projected coordinates. -/
def read (A : Flow M) (b : Chart M) (p : M) (v : TangentSpace I₃ p) :=
  (plane A b p v).2 / (plane A b p v).1

/-- Projective action.
Transport the representative to the target and read its slope. -/
def action (A : Flow M) (b d : Chart M) (t : ℝ) (p : M) (s : ℝ) :=
  read A d (A.act t p) (A.push t p (representative b p s))

/-- Coordinate expression for slope.
The common factor in the two coordinates cancels. -/
theorem read_eq (hv : A.Slope p u w r v) (hX : (coords b p (A.X p)).2 ≠ 0) :
    read A b p v = ratio (plane A b p u) (plane A b p w) r := by
  obtain ⟨k,hk,he⟩ := plane_slope hv hX
  simp only [read,he,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul,
    mul_div_mul_left _ _ hk,ratio]

/-- Conjugacy of the slope actions.
Project transport in the invariant frame to the target chart. -/
theorem intertwine (hb : Smooth b) (hp : p ∈ b.source)
    (hX : (coords b p (A.X p)).2 ≠ 0)
    (hX' : (coords d (A.act t p) (A.X (A.act t p))).2 ≠ 0)
    (h : Close (plane A b p u) (plane A b p w)) (hr : |r| ≤ 1)
    (ha : 0 < a) (hc : 0 < c) :
    action A b d t p (ratio (plane A b p u) (plane A b p w) r) =
      ratio (plane A d (A.act t p) (A.axis t p u a))
        (plane A d (A.act t p) (A.axis t p w c)) (c/a*r) :=
  read_eq ((hb.slope hp hX h hr).push t ha hc) hX'

/-- Nonzero first coordinate.
The cone bound prevents vanishing after projection. -/
theorem read_den (hv : A.Slope p u w r v) (hX : (coords b p (A.X p)).2 ≠ 0)
    (h : Close (plane A b p u) (plane A b p w)) (hr : |r| ≤ 1) :
    (plane A b p v).1 ≠ 0 := by
  obtain ⟨k,hk,he⟩ := plane_slope hv hX
  rw [he]
  exact mul_ne_zero hk (abs_pos.mp (lt_trans (by norm_num) (h.den hr).1))

/-- Differentiability in slope.
At fixed base point take the ratio of two affine functions. -/
theorem action_differentiable
    (hn : (plane A d (A.act t p) (A.push t p (representative b p s))).1 ≠ 0) :
    DifferentiableAt ℝ (action A b d t p) s := by
  let B : Coordinates →ₗ[ℝ] TangentSpace I₃ p :=
    (mfderiv Iᶜ I₃ b.symm (b p)).toLinearMap
  let L := (plane A d (A.act t p)).comp ((A.push t p).toLinearMap.comp B)
  let G := L.toContinuousLinearMap
  let y := fun s : ℝ => ((1:ℝ),s)
  have hy : DifferentiableAt ℝ y s :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have h := G.differentiableAt.comp s (hy.prodMk (differentiableAt_const 0))
  exact h.snd.div h.fst hn

/-- Derivative estimate in smooth frames.
Combine the exact slope action with the distortion bound at both endpoints. -/
theorem action_deriv (hb : Smooth b) (hp : p ∈ b.source)
    (hX : (coords b p (A.X p)).2 ≠ 0)
    (hX' : (coords d (A.act t p) (A.X (A.act t p))).2 ≠ 0)
    (h : Close (plane A b p u) (plane A b p w))
    (h' : Close (plane A d (A.act t p) (A.axis t p u a))
      (plane A d (A.act t p) (A.axis t p w c)))
    (hr : |r| < 1) (hr' : |c/a*r| ≤ 1) (ha : 0 < a) (hc : 0 < c) :
    let s := ratio (plane A b p u) (plane A b p w) r
    DifferentiableAt ℝ (action A b d t p) s ∧
      |deriv (action A b d t p) s| ≤ 40 * c/a := by
  have hd := action_differentiable
    (read_den ((hb.slope hp hX h hr.le).push t ha hc) hX' h' hr')
  refine ⟨hd,?_⟩
  rw [mul_div_assoc,← abs_of_pos (div_pos hc ha)]
  apply h.transfer h' hr.le hr' hd.hasDerivAt
  filter_upwards [continuous_abs.continuousAt (gt_mem_nhds hr)] with z hz
  exact intertwine hb hp hX hX' h hz.le ha hc

end Flows.Anosov.Flow.Normal
