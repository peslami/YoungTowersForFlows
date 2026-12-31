module

public import Flows.Anosov.Geometry.CurveSolve
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # A local first integral of a planar line field -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Flows.Anosov.Charts.FirstIntegral
open LocalFlow
local notation "D" => ℝ × ℝ
variable {η : ℝ} {u : D → ℝ} {p x : D} {g : D → ℝ → D}

/-- Planar vector field.
Fix the first component to be one so that time records horizontal displacement. -/
def vector (u : D → ℝ) (x : D) : D := (1,u x)

/-- Map from the transversal.
Start at height given by the second coordinate on the vertical transversal. -/
def map (g : D → ℝ → D) (p x : D) := g (p.1,x.2) x.1

/-- Initial parameter.
Use elapsed time zero at the chosen point. -/
def root (p : D) : D := (0,p.2)

/-- Horizontal derivative.
Hold the initial height fixed. -/
theorem horizontal {f : D → D} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => f (t,x.2)) (fderiv ℝ f x (1,0)) x.1 :=
  hf.hasFDerivAt.comp_hasDerivAt x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const _ x.2))

/-- Vertical derivative.
Hold the horizontal coordinate fixed. -/
theorem vertical {f : D → D} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => f (x.1,t)) (fderiv ℝ f x (0,1)) x.2 :=
  hf.hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const _ x.1).prodMk (hasDerivAt_id' x.2))

/-- Time derivative of the map.
The derivative in time is the vector field at the image. -/
theorem differential (hg : IntegralCurves (vector u) g p)
    (hf : ContDiffAt ℝ 1 (map g p) (root p)) :
    ∀ᶠ x in 𝓝 (root p), fderiv ℝ (map g p) x (1,0) = vector u (map g p x) := by
  have hc : ContinuousAt (fun x : D => ((p.1,x.2),x.1)) (root p) :=
    (continuousAt_const.prodMk continuousAt_snd).prodMk continuousAt_fst
  filter_upwards [hc.eventually hg.2,hf.eventually (by simp)] with x hx hd
  exact (horizontal (hd.differentiableAt one_ne_zero)).unique hx.2

/-- Restriction to the transversal.
The time zero map preserves each nearby transversal point. -/
theorem initial (hg : IntegralCurves (vector u) g p) :
    ∀ᶠ s in 𝓝 p.2, map g p (0,s) = (p.1,s) := by
  have hc : ContinuousAt (fun s => ((p.1,s),(0:ℝ))) p.2 :=
    (continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const
  exact (hc.eventually hg.2).mono fun _ h => h.1

/-- Derivative on the transversal.
Differentiate the initial value identity along the transversal. -/
theorem initial_derivative (hg : IntegralCurves (vector u) g p)
    (hf : ContDiffAt ℝ 1 (map g p) (root p)) :
    fderiv ℝ (map g p) (root p) (0,1) = (0,1) := by
  have h : HasDerivAt (fun s => map g p (0,s)) (0,1) p.2 :=
    ((hasDerivAt_const _ p.1).prodMk (hasDerivAt_id' _)).congr_of_eventuallyEq (initial hg)
  exact (vertical (hf.differentiableAt one_ne_zero)).unique h

/-- Invertible differential.
The vector field and the transversal direction span the plane. -/
theorem bijective (hg : IntegralCurves (vector u) g p)
    (hf : ContDiffAt ℝ 1 (map g p) (root p)) :
    Function.Bijective (fderiv ℝ (map g p) (root p)) := by
  let L := fderiv ℝ (map g p) (root p)
  have hs : Function.Surjective L := by
    rintro ⟨a,b⟩
    let c := b - a * u (map g p (root p))
    refine ⟨a • ((1,0) : D) + c • ((0,1) : D),?_⟩
    unfold L
    rw [map_add,map_smul,map_smul,(differential hg hf).self_of_nhds,
      initial_derivative hg hf]
    ext <;> simp [vector,c]
  exact ⟨(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr hs,hs⟩

/-- First integral.
Use the initial transversal coordinate of the local inverse to label the integral curves. -/
theorem plane (hu : HolderDerivative η u p) (he : 0 < η) (he' : η ≤ 1) :
    ∃ l : D → ℝ, HolderDerivative η l p ∧ l p = 0 ∧
      (∀ᶠ x in 𝓝 p, fderiv ℝ l x (vector u x) = 0) ∧ fderiv ℝ l p (0,1) = 1 := by
  have hv : HolderDerivative η (vector u) p :=
    (HolderDerivative.of_two he.le he' contDiffAt_const).prodMk hu
  obtain ⟨g,hg,hg'⟩ := solve hv he he'
  have h₁ : ContDiffAt ℝ 2 (fun x : D => ((p.1,x.2),x.1)) (root p) :=
    (contDiffAt_const.prodMk contDiffAt_snd).prodMk contDiffAt_fst
  have h₂ : HolderDerivative η (map g p) (root p) :=
    hg'.comp (g := Function.uncurry g) (f := fun x : D => ((p.1,x.2),x.1))
      (HolderDerivative.of_two he.le he' h₁) he.le
  have h₀ : map g p (root p) = p := (initial hg).self_of_nhds
  obtain ⟨r,hr,hr₀,hL,hR⟩ := h₂.invert he.le (bijective hg h₂.1)
  rw [h₀] at hr hr₀ hR
  let l := fun z => (r z).2-p.2
  have h₃ : ContDiffAt ℝ 2 (fun z : D => z.2-p.2) (r p) :=
    contDiffAt_snd.sub contDiffAt_const
  have hl : HolderDerivative η l p := (HolderDerivative.of_two he.le he' h₃).comp hr he.le
  have hd : ∀ᶠ z in 𝓝 (root p), ∀ v : D,
      fderiv ℝ l (map g p z) (fderiv ℝ (map g p) z v) = v.2 := by
    have h₄ : (l ∘ map g p) =ᶠ[𝓝 (root p)] fun z => z.2-p.2 := by
      filter_upwards [hL] with z hz
      exact congrArg (fun q : D => q.2-p.2) hz
    have h₅ : ContDiffAt ℝ 1 l (map g p (root p)) := by rw [h₀]; exact hl.1
    filter_upwards [h₄.eventually_nhds,h₂.1.eventually (by simp),
      h₂.1.continuousAt.eventually (h₅.eventually (by simp))] with z hz hz' hz'' v
    have h := (hz''.differentiableAt one_ne_zero).hasFDerivAt.comp z
      (hz'.differentiableAt one_ne_zero).hasFDerivAt
    have e := h.unique ((hasFDerivAt_snd.sub_const p.2).congr_of_eventuallyEq hz)
    exact DFunLike.congr_fun e v
  refine ⟨l,hl,by simp [l,hr₀,root],?_,?_⟩
  · have h₆ : Tendsto r (𝓝 p) (𝓝 (root p)) := hr₀ ▸ hr.1.continuousAt
    filter_upwards [hR,h₆.eventually hd,h₆.eventually (differential hg h₂.1)] with z hz h₇ h₈
    have h₉ := h₇ (1,0)
    change map g p (r z) = z at hz
    rw [h₈,hz] at h₉
    exact h₉
  · have h := hd.self_of_nhds (0,1)
    rw [initial_derivative hg h₂.1,h₀] at h
    exact h

end Flows.Anosov.Charts.FirstIntegral
