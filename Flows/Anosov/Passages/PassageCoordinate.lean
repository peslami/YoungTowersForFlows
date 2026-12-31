module

public import Flows.Anosov.Passages.PassageArea

/-! # Derivatives of the passage in coordinates -/

@[expose] public section
open Set Filter Manifold
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Flow.Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b c : Chart M} {p : M} {V : Volume M} {T J : ℝ}
    {f g : ℝ → ℝ} {F : Coordinates → Coordinates} {z : Coordinates}

/-- Projection of a derivative.
Differentiate the separated horizontal coordinate functions. -/
theorem projected (h : DifferentiableAt ℝ F z)
    (hf : DifferentiableAt ℝ f z.1.1) (hg : DifferentiableAt ℝ g z.1.2)
    (he : ∀ᶠ w in 𝓝 z, (F w).1 = (f w.1.1,g w.1.2)) (v : Coordinates) :
    (fderiv ℝ F z v).1 = (deriv f z.1.1 * v.1.1,deriv g z.1.2 * v.1.2) := by
  have hid := (hasFDerivAt_id (𝕜 := ℝ) z).fst
  have ha := hf.hasDerivAt.comp_hasFDerivAt z hid.fst
  have hb := hg.hasDerivAt.comp_hasFDerivAt z hid.snd
  have he' : (fun w => (F w).1) =ᶠ[𝓝 z] (fun w => (f w.1.1,g w.1.2)) := he
  have hh := he'.fderiv_eq (𝕜 := ℝ)
  exact DFunLike.congr_fun (h.hasFDerivAt.fst.fderiv.symm.trans (hh.trans (ha.prodMk hb).fderiv)) v

/-- Fixed-time passage.
Express the flow at a prescribed time in the initial and final charts. -/
def flight (A : Flow M) (b c : Chart M) (T : ℝ) := (c ∘ A.act T) ∘ b.symm

/-- Passage derivative.
Apply the chain rule in the two coordinates and the manifold. -/
theorem flight_deriv (hb : A.Adapted b) (hp : p ∈ b.source) (hc : A.Adapted c)
    (hq : A.act T p ∈ c.source)
    (hf : DifferentiableAt ℝ f (b p).1.1) (hg : DifferentiableAt ℝ g (b p).1.2)
    (he : ∀ᶠ w in 𝓝 (b p), (flight A b c T w).1 = (f w.1.1,g w.1.2)) (v : ℝ × ℝ) :
    (chartVector c (A.act T p) (mfderiv I₃ I₃ (A.act T) p (axis hb hp v))).1 =
      (deriv f (b p).1.1 * v.1,deriv g (b p).1.2 * v.2) := by
  have ht := ((A.spatial T).mdifferentiable (by decide) p)
  have hd := (hc.forward hq).comp p ht
  have hu := hb.back (b.map_source hp)
  have hh : MDifferentiableAt Iᶜ Iᶜ (flight A b c T) (b p) :=
    (show MDifferentiableAt I₃ Iᶜ (c ∘ A.act T) (b.symm (b p)) by rw [b.left_inv hp]; exact hd).comp _ hu
  have hr := mfderiv_comp_apply_of_eq (b p) hd hu (b.left_inv hp)
    (mfderiv I₃ Iᶜ b p (axis hb hp v))
  rw [hb.left hp,mfderiv_comp_apply p (hc.forward hq) ht,mfderiv_eq_fderiv] at hr
  exact (congrArg Prod.fst hr.symm).trans
    ((projected (mdifferentiableAt_iff_differentiableAt.mp hh) hf hg he _).trans
      (by change (deriv f _ * (chartVector b p (axis hb hp v)).1.1,
        deriv g _ * (chartVector b p (axis hb hp v)).1.2) = _; rw [axis_eq]))

end Flows.Anosov.Passage
