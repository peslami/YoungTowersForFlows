module

public import Flows.Anosov.Plante.CircuitClosed

/-! # Leaves defined by a primitive on the disk -/

@[expose] public section
open Manifold Bundle Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)

/-- Primitive on the disk of a box.
Use a continuously differentiable primitive on an open set covering the disk. -/
structure Potential where
  box : Chart M
  adapted : A.Adapted box
  W : Set (ℝ × ℝ)
  opened : IsOpen W
  covers : ∀ z ∈ box.target, z.1 ∈ W
  H : ℝ × ℝ → ℝ
  smooth : ContDiffOn ℝ 1 H W
  derivative : ∀ u ∈ W, fderiv ℝ H u = (A.coefficients box).linear u

variable {A}

/-- Existence of the primitive.
Apply the closed form construction on the full coordinate rectangle. -/
theorem Adapted.potential {b : Chart M} (hb : A.Adapted b) (hn : ¬ A.SmallCircuit) :
    ∃ F : A.Potential, F.box = b := by
  obtain ⟨r,s,h,hr,hs,hh,he⟩ := hb.1
  let I := Ioo (-r) r
  let J := Ioo (-s) s
  have hI : OrdConnected I := ordConnected_Ioo
  have hJ : OrdConnected J := ordConnected_Ioo
  have ho : IsOpen (I ×ˢ J) := isOpen_Ioo.prod isOpen_Ioo
  have hd : ∀ u ∈ I ×ˢ J, (u,(0:ℝ)) ∈ b.target :=
    fun u hu => by rw [he]; exact ⟨hu,neg_neg_of_pos hh,hh⟩
  obtain ⟨hc,hf⟩ := (hb.closed hn hI hJ hd).primitive (hb.continuous_coefficients hd)
    hI hJ ho (a := 0) (b := 0) ⟨neg_neg_of_pos hr,hr⟩ ⟨neg_neg_of_pos hs,hs⟩
  exact ⟨⟨b,hb,I ×ˢ J,ho,fun _ hz => (show _ from he ▸ hz).1,_,hc,hf⟩,rfl⟩

section
variable (F : A.Potential)

/-- Translation by the primitive.
Add the primitive to the height while keeping the disk coordinates fixed. -/
def Potential.shift : OpenPartialHomeomorph Coordinates Coordinates where
  toFun z := (z.1,z.2 + F.H z.1)
  invFun z := (z.1,z.2 - F.H z.1)
  source := Prod.fst ⁻¹' F.W
  target := Prod.fst ⁻¹' F.W
  map_source' _ h := h
  map_target' _ h := h
  left_inv' z _ := by simp
  right_inv' z _ := by simp
  open_source := F.opened.preimage continuous_fst
  open_target := F.opened.preimage continuous_fst
  continuousOn_toFun := continuousOn_fst.prodMk
    (continuousOn_snd.add (F.smooth.continuousOn.comp continuousOn_fst (fun _ h => h)))
  continuousOn_invFun := continuousOn_fst.prodMk
    (continuousOn_snd.sub (F.smooth.continuousOn.comp continuousOn_fst (fun _ h => h)))

/-- Chart with translated height.
Compose the adapted chart with the translation. -/
def Potential.chart : Chart M := F.box.trans F.shift

/-- Source of the translated chart.
The entire adapted source remains available. -/
theorem Potential.source : F.chart.source = F.box.source := by
  ext p
  exact ⟨fun h => h.1,fun hp => ⟨hp,F.covers _ (F.box.map_source hp)⟩⟩

/-- Graph at fixed translated height.
Recover the original height by subtracting the primitive. -/
def Potential.graph (t : ℝ) (u : ℝ × ℝ) : Coordinates := (u,t-F.H u)

/-- Leaf parametrization.
Apply the inverse chart to the graph. -/
def Potential.leaf (t : ℝ) (u : ℝ × ℝ) := F.box.symm (F.graph t u)

/-- Leaf domain.
Keep precisely the disk coordinates belonging to the translated target at this height. -/
def Potential.domain (t : ℝ) := {u | (u,t) ∈ F.chart.target}

/-- Openness of the leaf domain.
Pull the open target back to the fixed height slice. -/
theorem Potential.open_domain (t : ℝ) : IsOpen (F.domain t) :=
  F.chart.open_target.preimage (continuous_id.prodMk continuous_const)

variable {t : ℝ} {u : ℝ × ℝ}

/-- Base of a leaf point.
The disk coordinate belongs to the domain of the primitive. -/
theorem Potential.base (h : u ∈ F.domain t) : u ∈ F.W := h.1

/-- Graph inside the original chart.
Undo the translation at a point of the leaf domain. -/
theorem Potential.valid (h : u ∈ F.domain t) : F.graph t u ∈ F.box.target := h.2

/-- Regularity of the leaf.
Compose the differentiable graph with the inverse chart. -/
theorem Potential.regular (t : ℝ) : ContMDiffOn I₂ I₃ 1 (F.leaf t) (F.domain t) := by
  have hg : ContDiffOn ℝ 1 (F.graph t) (F.domain t) :=
    contDiffOn_id.prodMk (contDiffOn_const.sub (F.smooth.mono (fun _ h => F.base h)))
  exact F.adapted.2.2.1.comp hg.contMDiffOn (fun _ h => F.valid h)

/-- Leaf differential.
The vertical component cancels the transverse one-form. -/
theorem Potential.velocity (h : u ∈ F.domain t) (v : ℝ × ℝ) :
    mfderiv I₂ I₃ (F.leaf t) u v =
      mfderiv Iᶜ I₃ F.box.symm (F.graph t u) (v,-(A.coefficients F.box).linear u v) := by
  have he := (F.smooth.differentiableOn one_ne_zero).differentiableAt (F.opened.mem_nhds (F.base h))
  have hd := (hasFDerivAt_id (𝕜 := ℝ) u).prodMk (he.hasFDerivAt.const_sub t)
  change HasFDerivAt (F.graph t) _ u at hd
  have hm := mfderiv_comp_apply u (F.adapted.back (F.valid h))
    (mdifferentiableAt_iff_differentiableAt.mpr hd.differentiableAt) v
  rw [mfderiv_eq_fderiv,hd.fderiv,F.derivative u (F.base h)] at hm
  exact hm

/-- Tangent space of a leaf.
The range of the derivative equals the entire strong plane. -/
theorem Potential.tangent (h : u ∈ F.domain t) :
    (mfderiv I₂ I₃ (F.leaf t) u).range =
      A.stable (F.leaf t u) ⊔ A.unstable (F.leaf t u) := by
  let z := F.graph t u
  have hz := F.valid h
  have hp : F.leaf t u ∈ F.box.source := F.box.map_target hz
  ext w
  rw [← A.θ_zero_iff]
  constructor
  · rintro ⟨v,rfl⟩
    refine (congrArg (A.θ (F.leaf t u)) (F.velocity h v)).trans ?_
    have hh := F.adapted.pull (u := u) (t := t-F.H u) hz v (-(A.coefficients F.box).linear u v)
    exact hh.trans ((congrArg (fun a => a + -(A.coefficients F.box).linear u v)
      (A.pull_linear F.box u v)).trans (add_neg_cancel _))
  · intro hw
    let V := Adapted.chartVector F.box (F.leaf t u) w
    refine ⟨V.1,?_⟩
    have he : (F.box (F.leaf t u)).1 = u := congrArg Prod.fst (F.box.right_inv hz)
    rw [F.adapted.coordinates hp,he] at hw
    have hv : (V.1,-(A.coefficients F.box).linear u V.1) = V :=
      Prod.ext rfl (eq_neg_of_add_eq_zero_right hw).symm
    apply F.adapted.injective hp
    refine (congrArg (Adapted.chartVector F.box (F.leaf t u)) (F.velocity h V.1)).trans ?_
    rw [hv]
    exact F.adapted.right hz V

end
end Flows.Anosov.Flow
