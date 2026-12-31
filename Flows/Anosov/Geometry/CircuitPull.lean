module

public import Flows.Anosov.Geometry.CircuitChart

/-! # Pullback of the normalized one-form -/

@[expose] public section
open Manifold Bundle Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Flows.Anosov.Flow
open Circulation
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M) (b : Chart M)

/-- Pullback on the disk.
Apply the normalized form to the differential of the zero height section. -/
def pull (u : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  (A.θ (disk b u)).comp (mfderiv I₂ I₃ (disk b) u).toLinearMap

/-- Coefficients on the disk.
Evaluate the pullback on the two coordinate vectors. -/
def coefficients : Form where
  P x y := A.pull b (x,y) (1,0)
  Q x y := A.pull b (x,y) (0,1)

variable {A b} {u : ℝ × ℝ} {t : ℝ}

/-- Identification of tangent spaces.
Transport along an equality of base points preserves evaluation. -/
theorem θ_cast {p q : M} (he : p = q) (v : TangentSpace I₃ p) :
    A.θ q (tangentSpaceCast I₃ p q v) = A.θ p v := by
  subst q
  rfl

/-- Pullback in the flow box.
The horizontal part is independent of height and the vertical coefficient is one. -/
theorem Adapted.pull (hb : A.Adapted b) (h : (u,t) ∈ b.target) (v : ℝ × ℝ) (r : ℝ) :
    A.θ (b.symm (u,t)) (mfderiv Iᶜ I₃ b.symm (u,t) (v,r)) = A.pull b u v + r := by
  rw [hb.differential h,map_add,map_smul,A.θ_X,smul_eq_mul,mul_one,
    θ_cast (show A.act t (disk b u) = b.symm (u,t) from (hb.2.2.2.1 u t h).symm),A.θ_invariant]
  rfl

/-- Oriented segment.
Parametrize the projected side over the unit interval. -/
def side (u v : ℝ × ℝ) (s : ℝ) := (1-s) • u + s • v

/-- Form along the segment.
Evaluate the pulled back form on the displacement vector. -/
def along (A : Flow M) (b : Chart M) (u v : ℝ × ℝ) (s : ℝ) :=
  A.pull b (side u v s) (v-u)

/-- Velocity of the segment.
Differentiate the affine parametrization. -/
theorem side_deriv (u v : ℝ × ℝ) (s : ℝ) : HasDerivAt (side u v) (v-u) s := by
  have h := (((hasDerivAt_id' s).const_sub 1).smul_const u).add ((hasDerivAt_id' s).smul_const v)
  simpa only [neg_smul,one_smul,neg_add_eq_sub] using! h

/-- Evaluation on a lifted segment.
Use the total differential on the velocity and height derivative. -/
theorem Adapted.segment (hb : A.Adapted b) {v : ℝ × ℝ}
    {γ : ℝ → M} {T : ℝ → ℝ} {s r : ℝ} (ht : HasDerivAt T r s)
    (h : (side u v s,T s) ∈ b.target)
    (he : γ =ᶠ[𝓝 s] b.symm ∘ fun a => (side u v a,T a)) :
    A.θ (γ s) (mfderiv I₁ I₃ γ s 1) = A.along b u v s + r := by
  have hf := (side_deriv u v s).hasFDerivAt.prodMk ht.hasFDerivAt
  have hm := mfderiv_comp_apply s (hb.back h)
    (mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt) 1
  rw [mfderiv_eq_fderiv,hf.fderiv] at hm
  have hh : mfderiv I₁ I₃ (b.symm ∘ fun a => (side u v a,T a)) s 1 =
      mfderiv Iᶜ I₃ b.symm (side u v s,T s) (v-u,r) := by
    refine hm.trans ?_
    change mfderiv Iᶜ I₃ b.symm (side u v s,T s) ((1:ℝ) • (v-u),(1:ℝ) • r) = _
    rw [one_smul,one_smul]
  rw [he.mfderiv_eq]
  change A.θ (γ s) (tangentSpaceCast I₃ _ _ (mfderiv I₁ I₃
    (b.symm ∘ fun a => (side u v a,T a)) s 1)) = _
  rw [θ_cast he.eq_of_nhds.symm,hh]
  exact hb.pull h (v-u) r

/-- Height derivative on a strong lift.
The strong tangent lies in the kernel of the normalized form. -/
theorem Adapted.side_derivative (hb : A.Adapted b) {v : ℝ × ℝ} {γ : ℝ → M} {s : ℝ}
    (hc : ContMDiffOn I₁ I₃ 1 γ (Icc 0 1))
    (hp : ∀ a ∈ Icc (0:ℝ) 1, γ a ∈ b.source ∧ (b (γ a)).1 = side u v a)
    (hs : s ∈ Ioo (0:ℝ) 1)
    (hd : mfderiv I₁ I₃ γ s 1 ∈ A.stable (γ s) ⊔ A.unstable (γ s)) :
    HasDerivAt (fun a => (b (γ a)).2) (-A.along b u v s) s := by
  let T := fun a => (b (γ a)).2
  have hn := Icc_mem_nhds hs.1 hs.2
  have ht : ContDiffOn ℝ 1 T (Icc 0 1) :=
    (hb.2.1.comp hc (fun a ha => (hp a ha).1)).contDiffOn.snd
  have hf := ((ht.differentiableOn one_ne_zero).differentiableAt hn).hasDerivAt
  have he (a) (ha : a ∈ Icc (0:ℝ) 1) : (side u v a,T a) = b (γ a) := by
    rw [← (hp a ha).2]
  have hm : (side u v s,T s) ∈ b.target := by
    rw [he s (mem_of_mem_nhds hn)]
    exact b.map_source (hp s (mem_of_mem_nhds hn)).1
  have h := hb.segment (γ := γ) hf hm (eventuallyEq_of_mem hn (fun a ha => by
    rw [Function.comp_apply,he a ha,b.left_inv (hp a ha).1]))
  rw [A.θ_zero hd] at h
  exact (show deriv T s = -A.along b u v s by linarith) ▸ hf

end Flows.Anosov.Flow
