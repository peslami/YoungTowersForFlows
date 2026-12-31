module

public import ErgodicTheory.Suspension.Invariance
public import ErgodicTheory.NaturalExtension.Projection
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The invariant measure in phase space

The roof uses the future coordinate. The stable origin uses that future
and the projection of the symbolic past. The mean return time therefore
depends only on the future marginal.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Flows.Framework.NaturalExtension
open Past Tower

variable {ι X Y M : Type*} [MeasurableSpace ι] [MeasurableSpace X] [MetricSpace X]
    [MeasurableSpace Y] [MeasurableSpace M] {B : BranchData X Y ι} {q : ι → X → ℝ}
    {F : X → X} {A : ι → Set X} {ν : Measure X} {ζ : ℝ}

/-- Projection along an orbit. Start at the
stable origin and move by the elapsed time. -/
def orbit (ψ : BorelFlow M) (b : X × Y → M) (π : (ℕ → ι) → Y)
    (p : X × (ℕ → ι)) (s : ℝ) : M := ψ.act s (b (p.1, π p.2))

variable {ψ : BorelFlow M} {b : X × Y → M} {π : (ℕ → ι) → Y}

omit [MetricSpace X] in
/-- Measurable orbit projection. The entire orbit is
defined even outside the tower region. -/
theorem measurable_orbit (ψ : BorelFlow M) (hb : Measurable b) (hp : Measurable π) :
    Measurable (Function.uncurry (orbit ψ b π)) :=
  ψ.measurable.comp (measurable_snd.prodMk (hb.comp
    ((measurable_fst.comp measurable_fst).prodMk (hp.comp (measurable_snd.comp measurable_fst)))))

omit [MeasurableSpace Y] in
/-- Mean return time. The normalizing integral is
positive and equals the real mean embedded in the extended reals. -/
theorem mean (E : NaturalExtension B q F A ν ζ) (ht : Measurable B.timeS)
    (hi : Integrable B.timeS ν) {c : ℝ} (hc : 0 < c) (hl : ∀ᵐ x ∂ν, c ≤ B.timeS x) :
    let a := ∫⁻ p, ENNReal.ofReal (B.timeS p.1) ∂E.m
    a ≠ 0 ∧ a ≠ ⊤ ∧ a = ENNReal.ofReal (∫ x, B.timeS x ∂ν) := by
  have hm : MeasurePreserving Prod.fst E.m ν := ⟨measurable_fst, E.marginal⟩
  have hν : ν univ = 1 := by rw [← E.marginal, Measure.fst_univ, ← Measure.snd_univ, E.mass]
  have he := hm.lintegral_comp ht.ennreal_ofReal
  dsimp only
  rw [he, integral_eq_lintegral_of_nonneg_ae (hl.mono fun _ hx => hc.le.trans hx)
    ht.aestronglyMeasurable, ENNReal.ofReal_toReal hi.lintegral_lt_top.ne]
  refine ⟨?_, hi.lintegral_lt_top.ne, rfl⟩
  have hw := lintegral_mono_ae (f := fun _ => ENNReal.ofReal c)
    (g := fun x => ENNReal.ofReal (B.timeS x)) (hl.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
  rw [lintegral_const, hν, mul_one] at hw
  exact ((ENNReal.ofReal_pos.mpr hc).trans_le hw).ne'

/-- Measure of the Young structure. Project the
normalized tower measure to phase space. -/
noncomputable def phase (E : NaturalExtension B q F A ν ζ) (ψ : BorelFlow M)
    (b : X × Y → M) (π : (ℕ → ι) → Y) : Measure M :=
  (lift E.m (fun p => B.timeS p.1)).map (Function.uncurry (orbit ψ b π))

/-- Mass and invariance. The stable return relation
and the coding identity suffice, even for returns that are not first
returns. The assertion holds for all real times. -/
theorem phase_invariant (E : NaturalExtension B q F A ν ζ)
    (ht : Measurable B.timeS) (hi : Integrable B.timeS ν)
    {c : ℝ} (hc : 0 < c) (hl : ∀ᵐ x ∂ν, c ≤ B.timeS x)
    (hb : Measurable b) (hp : Measurable π)
    (he : ∀ᵐ p ∂E.m, π (prepend (E.label p.1) p.2) = B.stable (E.label p.1) (π p.2))
    (hr : ∀ i x, x ∈ A i → ∀ y, ψ.act (B.timeS x) (b (x,y)) = b (F x,B.stable i y)) :
    E.phase ψ b π univ = 1 ∧
      ∀ t, MeasurePreserving (ψ.act t) (E.phase ψ b π) (E.phase ψ b π) := by
  have hm : MeasurePreserving Prod.fst E.m ν := ⟨measurable_fst, E.marginal⟩
  have ho := measurable_orbit ψ hb hp
  have hroof : Measurable fun p : X × (ℕ → ι) => B.timeS p.1 := ht.comp measurable_fst
  let _ : IsFiniteMeasure E.m := ⟨by rw [← Measure.snd_univ, E.mass]; exact ENNReal.one_lt_top⟩
  constructor
  · obtain ⟨h0,hf,_⟩ := E.mean ht hi hc hl
    rw [phase, Measure.map_apply ho MeasurableSet.univ, preimage_univ]
    exact lift_mass E.m hroof h0 hf
  · refine invariant E.preserves hroof
      (hm.quasiMeasurePreserving.ae (hl.mono fun _ hx => hc.le.trans hx)) ho
      (fun p t s => ψ.add t s _) ?_
    filter_upwards [hm.quasiMeasurePreserving.ae E.strip, he] with p hu hv
    intro s
    simp only [orbit, forward, hv, add_comm (B.timeS p.1) s, ψ.add,
      hr (E.label p.1) p.1 hu]

end Flows.Framework.NaturalExtension
