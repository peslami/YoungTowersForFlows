module

public import ErgodicTheory.Spectral.StrongContinuity
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Ergodicity and descent of the eigenfunction condition -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.BorelFlow

variable {M N : Type*} [MeasurableSpace M] [MeasurableSpace N]
    {ψ : BorelFlow M} {φ : BorelFlow N} {μ : Measure M} {ν : Measure N}

/-- Constant eigenfunctions.
The eigenvalue equation is in the square integral space at each time. -/
def EigenConstants (ψ : BorelFlow M) (μ : Measure M)
    (h : ∀ t, MeasurePreserving (ψ.act t) μ μ) : Prop :=
  ∀ (b : ℝ) (f : Lp ℂ 2 μ), (∀ t : ℝ, Lp.compMeasurePreserving _ (h t) f =
    Complex.exp (↑(b*t)*Complex.I) • f) → ∃ c : ℂ, ∀ᵐ x ∂μ, f x = c

/-- Ergodicity of a flow.
For each time the invariant set may have a different exceptional set. -/
def Ergodic (ψ : BorelFlow M) (μ : Measure M) : Prop :=
  ∀ s : Set M, NullMeasurableSet s μ → (∀ t, ∀ᵐ x ∂μ, ψ.act t x ∈ s ↔ x ∈ s) →
    μ s = 0 ∨ μ sᶜ = 0

variable {h : ∀ t, MeasurePreserving (ψ.act t) μ μ}

/-- Invariant indicators.
Apply the zero frequency case to the indicator of a set invariant
up to null sets. Its constant value determines which set is null. -/
theorem EigenConstants.ergodic [IsFiniteMeasure μ] (hc : ψ.EigenConstants μ h) :
    ψ.Ergodic μ := by
  intro s hs ht
  let u := s.indicator (fun _ => (1 : ℂ))
  have hu : MemLp u 2 μ := (memLp_const _).indicator hs
  have hinv (t : ℝ) : Lp.compMeasurePreserving _ (h t) (hu.toLp u) =
      Complex.exp (↑((0 : ℝ)*t)*Complex.I) • hu.toLp u := by
    simp only [zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_smul]
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ (h t)).trans ?_
    filter_upwards [hu.coeFn_toLp,(h t).quasiMeasurePreserving.ae hu.coeFn_toLp,ht t]
      with x hx hy he
    rw [Function.comp_apply,hy,hx]
    by_cases hx' : x ∈ s
    · simp [u,hx',he.mpr hx']
    simp [u,hx',mt he.mp hx']
  obtain ⟨c,hc'⟩ := hc 0 _ hinv
  have he : ∀ᵐ x ∂μ, u x = c := hu.coeFn_toLp.symm.trans hc'
  by_cases h0 : c = 0
  · left
    apply compl_mem_ae_iff.mp
    filter_upwards [he] with x hx
    intro hxs
    simp [u,hxs,h0] at hx
  right
  apply mem_ae_iff.mp
  filter_upwards [he] with x hx
  by_contra hxs
  simp [u,hxs] at hx
  exact h0 hx.symm

/-- Descent to a factor.
Pull back the observable through a measure preserving projection.
Intertwining at each fixed time preserves its eigenvalue equation. -/
theorem EigenConstants.factor (hc : ψ.EigenConstants μ h)
    (k : ∀ t, MeasurePreserving (φ.act t) ν ν)
    {π : M → N} (hp : MeasurePreserving π μ ν)
    (hi : ∀ t, ∀ᵐ x ∂μ, π (ψ.act t x) = φ.act t (π x)) :
    φ.EigenConstants ν k := by
  intro b f he
  let g := Lp.compMeasurePreserving π hp f
  have hg : ⇑g =ᵐ[μ] ⇑f ∘ π := Lp.coeFn_compMeasurePreserving f hp
  have ht (t : ℝ) : Lp.compMeasurePreserving _ (h t) g =
      Complex.exp (↑(b*t)*Complex.I) • g := by
    have hf := Lp.coeFn_compMeasurePreserving f (k t)
    rw [he t] at hf
    have hu := hf.symm.trans (Lp.coeFn_smul _ f)
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving g (h t)).trans
      (EventuallyEq.trans ?_ (Lp.coeFn_smul _ g).symm)
    filter_upwards [hg,(h t).quasiMeasurePreserving.ae hg,hi t,hp.quasiMeasurePreserving.ae hu]
      with x hx hy hz hw
    simp only [Function.comp_apply,Pi.smul_apply] at *
    rw [hy,hz,hw,hx]
  obtain ⟨c,ha⟩ := hc b g ht
  refine ⟨c,?_⟩
  have hm : MeasurableSet {x | f x = c} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable f).measurable measurable_const
  exact (ae_map_iff hp.measurable.aemeasurable hm).mpr (hg.symm.trans ha) |>.filter_mono
    (by rw [hp.map_eq])

end Flows.Framework.BorelFlow
