module

public import Flows.Framework.Decay.RecoveryVersion

/-! # The density factor in the recovered profiles -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {Ready : ℝ → (ℝ → (M → ℝ) → ℝ) → Prop} {w : Profile X Y} {γ : ℝ}
    {V : T.Realization}

/-- Recovery on symbolic pasts.
Record the height estimates and the observation formula from
Lemma 8.1. The density is that of the natural extension, and the
plaque past is obtained by coding the symbolic past. -/
def RecoveryInput (V : T.Realization) (Ready : ℝ → (ℝ → (M → ℝ) → ℝ) → Prop) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ q : ℝ, 1 ≤ q → ∀ I, Ready q I →
    ∃ (P : ℕ → ℕ → (ℕ → ι) → Profile X Y) (v : ℕ → ℕ → (ℕ → ι) → ℝ),
      Recovery.Identity V.E.m.snd P ψ T.u T.ν I ∧
      (∀ k e, e ≤ k → Integrable (v k e) V.E.m.snd) ∧
      (∀ k, Recovery.level V.E.m.snd v k ≤ C*Real.exp (-c*(q+k))) ∧
      ∀ᵐ y ∂V.E.m.snd, ∀ k e, e ≤ k → ∃ (f : ℝ → ℝ) (hf : SobolevLine f),
        (P k e y).past = V.π y ∧
        (∀ x s, (P k e y).value x s = V.E.H x y * f s) ∧
        (∀ s, C*(q+k) < |s| → f s = 0) ∧
        hf.normH1 ≤ C*Real.exp (C*(q+k)) ∧ v k e y = ‖hf.finite.toLp f‖

/-- Hölder factor in recovery.
The common density bounds and the diameter bound for the future
space supply the two estimates at every smaller exponent. -/
theorem RecoveryInput.expansion (h : V.RecoveryInput Ready) (hg : 0 < γ) (hg' : γ ≤ T.ζ) :
    Recovery.Expansion Ready V.E.m.snd ψ T.u T.ν γ := by
  obtain ⟨C,c,hC,hc,hs⟩ := h
  obtain ⟨L,hL,hl⟩ := V.E.bounds
  obtain ⟨D,hD,hd⟩ := V.E.holder
  refine ⟨L+D,C,c,by positivity,hC,hc,fun q hq I hi => ?_⟩
  obtain ⟨P,v,he,hv,hb,hp⟩ := hs q hq I hi
  apply Recovery.repair V.E.mass he hv hb
  filter_upwards [hp] with y hy
  intro k e hk
  obtain ⟨f,hf,_,eq,hσ,hn,hv'⟩ := hy k e hk
  refine ⟨fun x => V.E.H x y,f,hf,⟨eq,?_,?_,hσ⟩,hn,hv'⟩
  · intro x
    rw [abs_of_pos ((inv_pos.mpr hL).trans_le (hl x y).1)]
    exact (hl x y).2.trans (le_add_of_nonneg_right hD)
  intro x z
  refine (hd x z y).trans (mul_le_mul (le_add_of_nonneg_left hL.le) ?_
    (by positivity) (by positivity))
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp dist_nonneg (T.distortion.diameter x z)
    hg' (fun _ hz => by linarith)

/-- Uniform one-step reduction.
Apply the joint estimate with the normalized symbolic past
measure and the unstable origins of the given realization. -/
theorem RecoveryInput.step (h : V.RecoveryInput Ready) (hw : w.Reference)
    (hg : 0 < γ) (hg' : γ < T.ζ/2) (hr : Recovery.Replacement Ready w ψ T.u T.ν γ) :
    w.UniformStep ψ T.u T.ν γ := by
  let _ := T.phase_borel
  exact Recovery.one_step hw T.unstable_origin T.mass V.E.mass hr
    (h.expansion hg (by linarith))

/-- Centered decay from replacement and recovery.
The ready profiles may depend on the amplitude exponent. Only
the reference must be fixed across exponents. -/
theorem centered_of_recovery (V : T.Realization) (hw : w.Reference)
    (h : ∀ γ : ℝ, 0 < γ → γ < T.ζ/2 → ∃ Ready, V.RecoveryInput Ready ∧
      Recovery.Replacement Ready w ψ T.u T.ν γ) : T.CenteredDecay := by
  apply YoungStructure.centered_of_step hw
  intro γ hg hg'
  obtain ⟨_,hs,hr⟩ := h γ hg hg'
  exact hs.step hw hg hg' hr

end Flows.Framework.YoungStructure.Realization
